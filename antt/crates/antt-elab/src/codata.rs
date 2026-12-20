// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Codata by copatterns, as sugar. A `coinductive record` and a definition by copatterns are written out as ordinary text over the M-types
//! of `std.M.Indexed` and the kit `std.Codata`: [`expand_text`] says what each stands for. A file is read with them written out
//! ([`crate::written_out`]), and `antt expand` prints that text; an error in what a declaration is written out as is placed at the
//! declaration's first line ([`crate::span::WRITTEN_OUT`]). A text that is checked as it is written refuses both (`CodataNotWrittenOut`).
//! Nothing behind the parser knows of either.
//!
//! What a `coinductive record R` stands for: a record `R-Shape` of its plain fields, a data type `R-Pos` with a constructor `R-at-g` for each
//! corecursive field `g`, the container `R-S R-P R-next` over the index `R-ix`, the record `R` that holds an M-type of it, each field's
//! observation `R-f`, `R-build` and `R-cofix` to define a value by its observations, a law `R-f-law` for each, and `R-coind`.
//! What a definition by copatterns `h` stands for: its step `h-step`, `h` itself by `R-cofix`, `h-unfold`, and a law `h-f` for each clause.
//!
//! All that is read here is read off the tokens and the tree of the text as written; nothing is resolved. What the types say is the type
//! checker's to hold: the written-out text repeats what the user wrote where it matters, so that a wrong reading is refused there.

use antt_terms::StackBudget;

use crate::cst::{Binder, Cst, Decl, DeclId, Expr, ExprId, FieldDecl, Item, Mark, RecordDecl};
use crate::error::SyntaxError;
use crate::matter::parse::{Finding, Slip};
use crate::span::{Span, WRITTEN_OUT, WRITTEN_OUT_ENDS};
use crate::token::{TokIx, TokKind, Tokens};

/// A declaration with sugar: where it stands in the file, and where what it stands for stands in the expanded text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Region {
    pub(crate) old: Span,
    pub(crate) new: Span,
}

/// A refusal of the expanded text, as one of the file: the templates are at fault, at the declaration whose text it is in.
fn at_fault(e: SyntaxError, regions: &[Region]) -> SyntaxError {
    let at = e.span.start;
    let region = (regions.iter())
        .find(|r| r.new.start <= at && at <= r.new.end)
        .or(regions.first());
    match region {
        Some(r) => SyntaxError::of(
            r.old,
            Finding::CodataExpansion {
                said: crate::parse::quoted_text(e.message.to_string()),
            },
        ),
        None => e,
    }
}

/// What `src` reads as once its `coinductive record`s and definitions by copatterns are written out, or `None` if it has neither. The
/// text that comes back parses; a declaration of none of the forms that are written out is refused.
pub(crate) fn expand(src: &str, stack: StackBudget) -> Result<Option<String>, SyntaxError> {
    let guests = || crate::token::Guests::none_on(stack);
    let toks = crate::layout::layout_raw(src, crate::token::lex_with(src, guests())?)?;
    let cst = crate::parse::parse(src, &toks, stack)?;
    let Some((text, regions)) = expand_text(src, &toks, &cst)? else {
        return Ok(None);
    };
    let fault = |e| at_fault(e, &regions);
    let toks = crate::token::lex_with(&text, guests()).map_err(fault)?;
    let toks = crate::layout::layout(&text, toks).map_err(fault)?;
    crate::parse::parse(&text, &toks, stack).map_err(fault)?;
    Ok(Some(text))
}

/// Whether `src` may hold codata: it has the word `coinductive`, or a `.` that stands apart from what is before it and is followed by a
/// name. A copattern is a projection that stands apart from the token before it, so a text that fails this has no codata and is not
/// parsed a second time (of 11,176 `.antt` files in the repository, 9 have a `.` after a blank and 3 the word).
pub(crate) fn may_hold_codata(src: &str) -> bool {
    src.contains("coinductive")
        || src.as_bytes().windows(3).any(|w| {
            matches!(w[0], b' ' | b'\t' | b'\n' | b'\r' | b'}')
                && w[1] == b'.'
                && !matches!(w[2], b' ' | b'\t' | b'\n' | b'\r' | b'.')
        })
}

/// The text that a reader with no way to report takes for `src`: written out, if it has codata. A text whose codata is refused stays as
/// written, and the parser refuses it ([`said_why`]).
pub(crate) fn read_as(src: String) -> String {
    crate::written_out(&src).ok().flatten().unwrap_or(src)
}

/// A parser's refusal of codata that is not written out, as the refusal of the expander that says why it could not be written out;
/// any other refusal as it is. Not for [`crate::parse::parse`] itself, which the expander calls.
pub(crate) fn said_why(e: SyntaxError, src: &str, stack: StackBudget) -> SyntaxError {
    if e.message.matter().map(|it| it.code()) != Some("codata-not-written-out") {
        return e;
    }
    match expand(src, stack) {
        Err(why) => why,
        Ok(_) => e,
    }
}

/// The text that `src` stands for, if it has codata, and where each declaration with sugar stands in both; or the refusal of a declaration
/// whose sugar is not of the forms that are written out.
pub(crate) fn expand_text(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
) -> Result<Option<(String, Vec<Region>)>, SyntaxError> {
    let r = Reader { src, toks, cst };
    let mut edits = Vec::new();
    r.decls(&cst.file, &mut edits)?;
    r.stray(&edits)?;
    if edits.is_empty() {
        return Ok(None);
    }
    edits.sort_by_key(|(old, ..)| old.start);
    let (mut text, mut regions, mut from) = (String::with_capacity(src.len() * 3), Vec::new(), 0);
    for (old, new) in edits {
        text.push_str(&src[from..old.start as usize]);
        let start = text.len() as u32;
        // (the marks by which `LineMap` counts these lines as the declaration's first line as written)
        let line = src[..old.start as usize].rfind('\n').map_or(0, |at| at + 1);
        let indent = " ".repeat(src[line..old.start as usize].chars().count());
        let takes = 1 + src[old.start as usize..old.end as usize]
            .matches('\n')
            .count();
        text.push_str(&format!(
            "{WRITTEN_OUT}{takes}⟫\n{indent}{new}\n{indent}{WRITTEN_OUT_ENDS}"
        ));
        regions.push(Region {
            old,
            new: Span {
                start,
                end: text.len() as u32,
            },
        });
        from = old.end as usize;
    }
    text.push_str(&src[from..]);
    Ok(Some((text, regions)))
}

/// One edit: the declaration's place, and what it stands for.
type Edit = (Span, String);

struct Reader<'a> {
    src: &'a str,
    toks: &'a Tokens,
    cst: &'a Cst,
}

/// The names that a field of a coinductive record cannot have.
const TAKEN: [&str; 12] = [
    "raw", "Shape", "Pos", "S", "P", "next", "ix", "wrap", "shape", "build", "cofix", "coind",
];

/// One parameter of a record, or one place of a definition's seed.
#[derive(Clone)]
struct Place {
    name: String,
    ty: String,
    /// `{` or `⦃`, or none for an explicit one
    open: Option<(String, String)>,
}

/// One domain of a field's or a signature's type: binder groups, or a type with no binder.
enum Dom<'c> {
    Binders(&'c [Binder]),
    Type(ExprId),
}

/// A record applied, read off the tokens: its name, the stem of what it is built from, and the arguments as `R-ix` takes them.
struct Applied {
    pre: String,
    args: String,
}

/// A field of a coinductive record.
struct Field {
    label: String,
    kind: FieldKind,
}

enum FieldKind {
    /// its type, as written
    Plain(String),
    Corecursive {
        /// the domains as written, up to the last arrow; empty if none
        dom: String,
        /// each domain as binders with names, `(x : A) → `, each with its arrow
        dom_plus: String,
        /// the names of its binders, in order
        xs: Vec<String>,
        /// the codomain as written
        cod: String,
        /// the codomain's arguments, as `R-ix` takes them
        args: String,
    },
}

impl<'a> Reader<'a> {
    fn written(&self, t: TokIx) -> &'a str {
        self.toks.written(self.src, t)
    }

    fn spelled(&self, t: TokIx) -> &'a str {
        self.toks.text(self.src, t)
    }

    fn slice(&self, (a, b): (TokIx, TokIx)) -> &'a str {
        &self.src[self.toks.span(a).start as usize..self.toks.span(b).end as usize]
    }

    fn expr_text(&self, e: ExprId) -> &'a str {
        self.slice(self.cst.expr_toks(e))
    }

    fn refuse(&self, t: TokIx, finding: Finding) -> SyntaxError {
        SyntaxError::of(self.toks.span(t), finding)
    }

    /// Each name token from `a` to `b`.
    fn names(&self, (a, b): (TokIx, TokIx)) -> impl Iterator<Item = TokIx> + '_ {
        (a.0..=b.0)
            .map(TokIx)
            .filter(|t| matches!(self.toks.toks[t.ix()].kind, TokKind::Name | TokKind::QName))
    }

    fn decl_span(&self, first: DeclId, last: DeclId) -> Span {
        let (a, b) = (
            self.cst.first_of_a_decl(first),
            self.cst.last_of_a_decl(last),
        );
        Span {
            start: self.toks.span(a).start,
            end: self.toks.span(b).end,
        }
    }

    /// The marks around a declaration, and what they mark.
    fn unmarked(&self, mut d: DeclId) -> (Vec<&'a Mark>, DeclId) {
        let mut marks = Vec::new();
        while let Decl::Marked { mark, inner, .. } = self.cst.decl(d) {
            marks.push(mark);
            d = *inner;
        }
        (marks, d)
    }

    /// The coinductive records of the file, by name.
    fn coinductive(&self) -> Vec<(&'a str, &'a RecordDecl)> {
        (self.cst.decls.iter())
            .filter_map(|d| match d {
                Decl::Record(r) if r.coinductive.is_some() => Some((self.spelled(r.name), r)),
                _ => None,
            })
            .collect()
    }

    /// Whether the file declares `name` otherwise than as a coinductive record.
    fn declared_otherwise(&self, name: &str) -> bool {
        (self.cst.decls.iter()).any(|d| match d {
            Decl::Record(r) => r.coinductive.is_none() && self.spelled(r.name) == name,
            Decl::Data(it) => self.spelled(it.name) == name,
            Decl::Sig { name: n, .. } => self.spelled(*n) == name,
            _ => false,
        })
    }

    /// The edits of a list of declarations, and of the blocks among them (a loop over the lists still to read, not a recursion).
    fn decls(&self, file: &'a [DeclId], edits: &mut Vec<Edit>) -> Result<(), SyntaxError> {
        let mut lists = vec![file];
        while let Some(list) = lists.pop() {
            let mut k = 0;
            while k < list.len() {
                let (marks, d) = self.unmarked(list[k]);
                match self.cst.decl(d) {
                    Decl::Record(r) if r.coinductive.is_some() => {
                        let public = marks.iter().any(|m| matches!(m, Mark::Pub));
                        let old = self.decl_span(list[k], list[k]);
                        edits.push((old, self.record(r, public, list[k])?));
                    }
                    Decl::Sig { name, .. } => {
                        let h = self.spelled(*name);
                        let mut last = k;
                        let mut copatterns = false;
                        while let Some(next) = list.get(last + 1) {
                            match self.cst.decl(*next) {
                                Decl::Def { lhs, .. } if self.head(*lhs) == Some(h) => {
                                    copatterns |= self.copattern_at(*lhs).is_some();
                                }
                                Decl::Unfolding { .. } => {}
                                _ => break,
                            }
                            last += 1;
                        }
                        if copatterns {
                            let old = self.decl_span(list[k], list[last]);
                            let text = self.copatterns(list[k], &marks, d, &list[k + 1..=last])?;
                            edits.push((old, text));
                            k = last;
                        }
                    }
                    Decl::Module { body, .. } => lists.push(&body.items),
                    _ => {}
                }
                k += 1;
            }
        }
        Ok(())
    }

    /// Refuses a clause with a copattern that no edit took in: one in a `where` block, in a `mutual` block, or under no signature.
    fn stray(&self, edits: &[Edit]) -> Result<(), SyntaxError> {
        for d in &self.cst.decls {
            if let Decl::Def { lhs, .. } = d
                && let Some(field) = self.copattern_at(*lhs)
            {
                let at = self.toks.span(field).start;
                if !edits
                    .iter()
                    .any(|(old, ..)| old.start <= at && at < old.end)
                {
                    return Err(self.refuse(field, Finding::CopatternSignature));
                }
            }
        }
        Ok(())
    }

    /// The name that a clause's left side begins with.
    fn head(&self, lhs: ExprId) -> Option<&'a str> {
        match self.cst.expr(lhs) {
            Expr::Seq(items) => match items.first()? {
                Item::Name(t) => Some(self.spelled(*t)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The first projection that stands apart on the top level of a clause's left side.
    fn copattern_at(&self, lhs: ExprId) -> Option<TokIx> {
        let Expr::Seq(items) = self.cst.expr(lhs) else {
            return None;
        };
        (items.iter().skip(1)).find_map(|it| match it {
            Item::Proj(t) if self.apart(*t) => Some(*t),
            _ => None,
        })
    }

    fn apart(&self, t: TokIx) -> bool {
        t.0 > 0 && self.toks.toks[t.ix() - 1].span.end != self.toks.toks[t.ix()].span.start
    }

    /// Refuses a name that ends in `⁺`.
    fn not_taken(&self, t: TokIx) -> Result<(), SyntaxError> {
        match self.spelled(t).ends_with('⁺') {
            true => Err(self.refuse(t, Finding::CodataNameTaken)),
            false => Ok(()),
        }
    }

    /// The domains of a type, cut at its arrows, and its codomain.
    fn domains(&self, mut e: ExprId) -> (Vec<Dom<'a>>, ExprId) {
        let mut doms = Vec::new();
        loop {
            match self.cst.expr(e) {
                Expr::Pi { binders, cod, .. } => {
                    doms.push(Dom::Binders(binders));
                    e = *cod;
                }
                Expr::Arrow { dom, cod, .. } => {
                    doms.push(Dom::Type(*dom));
                    e = *cod;
                }
                _ => return (doms, e),
            }
        }
    }

    /// Whether token `t` names the record `name`: the name, or for a name with holes, one of its parts.
    fn names_record(&self, t: TokIx, name: &str) -> bool {
        let it = self.spelled(t);
        match name.contains('◌') {
            true => name.split('◌').any(|part| !part.is_empty() && part == it),
            false => it == name,
        }
    }

    /// `e` read as the record `name` applied to arguments at its top level.
    fn applied(&self, e: ExprId, name: &str) -> Option<Applied> {
        let Expr::Seq(items) = self.cst.expr(e) else {
            return None;
        };
        let pre = stem(name);
        if !name.contains('◌') {
            let (Item::Name(head) | Item::QName(head)) = items.first()? else {
                return None;
            };
            if self.spelled(*head) != name {
                return None;
            }
            let args = match items.len() {
                1 => String::new(),
                n => {
                    let first = self.cst.item_toks(&items[1]).0;
                    let last = self.cst.item_toks(&items[n - 1]).1;
                    format!(" {}", self.slice((first, last)))
                }
            };
            return Some(Applied { pre, args });
        }
        // the parts in order on the top level, the items between them each one argument
        let pieces: Vec<&str> = name.split('◌').collect();
        let (mut at, mut args) = (0, String::new());
        for (k, part) in pieces.iter().enumerate() {
            if k > 0 {
                // a hole: the items up to the next part, or to the end
                let next = pieces.get(k).filter(|p| !p.is_empty());
                let ends = match next {
                    Some(part) => (at..items.len()).find(|j| self.is_part(&items[*j], part))?,
                    None if k == pieces.len() - 1 => items.len(),
                    None => return None,
                };
                if ends == at {
                    return None;
                }
                let first = self.cst.item_toks(&items[at]).0;
                let last = self.cst.item_toks(&items[ends - 1]).1;
                args.push_str(&format!(" ({})", self.slice((first, last))));
                at = ends;
            }
            if !part.is_empty() {
                if !items.get(at).is_some_and(|it| self.is_part(it, part)) {
                    return None;
                }
                at += 1;
            }
        }
        (at == items.len()).then_some(Applied { pre, args })
    }

    fn is_part(&self, it: &Item, part: &str) -> bool {
        matches!(it, Item::Name(t) if self.spelled(*t) == part)
    }

    /// The text that a `coinductive record` stands for.
    fn record(&self, r: &RecordDecl, public: bool, whole: DeclId) -> Result<String, SyntaxError> {
        let name = self.written(r.name);
        self.not_taken(r.name)?;
        let pre = stem(name);
        let v = if public { "pub " } else { "" };
        let col = self.toks.toks[self.cst.first_of_a_decl(whole).ix()].col;
        let (lv, lvk) = self.levels(r.levels.as_ref());
        let params = self.params(&r.params)?;
        for p in &r.params {
            if let Binder::Typed(b) | Binder::Implicit(b) = p {
                for n in &b.names {
                    self.not_taken(*n)?;
                }
            }
        }
        let u = self.expr_text(r.ty);
        let n = params.len();
        let k = format!("{pre}-S {pre}-P {pre}-next");
        let ix = ix_type(&params);
        let ix_p = tuple(params.iter().map(|p| p.name.clone()));
        let at = |e: &str| (0..n).map(|j| format!(" {e}.{j}")).collect::<String>();
        let unpack = |e: &str| {
            (params.iter().enumerate())
                .map(|(j, p)| format!("let {} = {e}.{j} in ", p.name))
                .collect::<String>()
        };
        let applied = |args: &[String]| {
            let mut s = name.to_string();
            for (p, a) in params.iter().zip(args) {
                match p.open {
                    Some(_) => s.push_str(&[" {", &p.name, " = ", a, "}"].concat()),
                    None => s.push_str(&format!(" {a}")),
                }
            }
            s
        };
        let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let r_p = applied(&names);
        let r_i = applied(&(0..n).map(|j| format!("i⁺.{j}")).collect::<Vec<_>>());
        let r_at = applied(&(0..n).map(|j| format!("(at⁺ y⁺).{j}")).collect::<Vec<_>>());
        let p_names = names.iter().map(|it| format!(" {it}")).collect::<String>();
        let plus = arrowed(&groups(&params, Some(("(", ")"))));
        let all_implicit = arrowed(&groups(&params, Some(("{", "}"))));
        let as_written = match (r.params.first(), r.params.last()) {
            (Some(a), Some(b)) => format!(" {}", self.slice((binder_toks(a).0, binder_toks(b).1))),
            _ => String::new(),
        };
        let implicit_pats = names
            .iter()
            .map(|it| ["{", it, "} "].concat())
            .collect::<String>();
        let fields = self.fields(r, name)?;
        let mut lines: Vec<String> = Vec::new();
        let mut decl = |it: Vec<String>| {
            if !lines.is_empty() {
                lines.push(String::new());
            }
            lines.extend(it);
        };
        // the plain fields, as written, at their own columns
        let mut shape = vec![format!(
            "{v}record {pre}-Shape{lv}{} : {u} where",
            spaced(&groups(&params, Some(("(", ")"))))
        )];
        let mut pos = vec![format!(
            "{v}data {pre}-Pos{lv}{} : {u} where",
            spaced(&groups(&params, Some(("(", ")"))))
        )];
        for (f, item) in fields.iter().zip(r.fields.items.iter()) {
            let FieldDecl::Field {
                public,
                name: label,
                ty,
                ..
            } = item
            else {
                continue;
            };
            let first = public.unwrap_or(*label);
            let indent = " ".repeat((self.toks.toks[first.ix()].col - col) as usize);
            match &f.kind {
                FieldKind::Plain(_) => {
                    shape.push(format!(
                        "{indent}{}",
                        self.slice((first, self.cst.expr_toks(*ty).1))
                    ));
                }
                FieldKind::Corecursive { dom, .. } => {
                    pos.push(format!(
                        "{indent}{pre}-at-{} : {}{pre}-Pos{p_names}",
                        f.label,
                        arrow_after(dom)
                    ));
                }
            }
        }
        decl(shape);
        decl(pos);
        let ix_pats = (params.iter())
            .map(|p| match &p.open {
                Some((open, close)) => format!(" {open}{}{close}", p.name),
                None => format!(" {}", p.name),
            })
            .collect::<String>();
        decl(vec![
            format!(
                "abbrev {v}{pre}-ix{lv} :{as_written}{} {ix}",
                if n == 0 { "" } else { " →" }
            ),
            format!("{pre}-ix{ix_pats} = {ix_p}"),
        ]);
        decl(vec![
            format!("abbrev {v}{pre}-S{lv} : {ix} → {u}"),
            format!("{pre}-S i⁺ = {pre}-Shape{}", at("i⁺")),
        ]);
        decl(vec![
            format!("abbrev {v}{pre}-P{lv} : (i⁺ : {ix}) → {pre}-S i⁺ → {u}"),
            format!("{pre}-P i⁺ s⁺ = {pre}-Pos{}", at("i⁺")),
        ]);
        let mut next = vec![format!(
            "abbrev {v}{pre}-next{lv} : (i⁺ : {ix}) (s⁺ : {pre}-S i⁺) → {pre}-P i⁺ s⁺ → {ix}"
        )];
        for f in &fields {
            if let FieldKind::Corecursive { xs, args, .. } = &f.kind {
                next.push(format!(
                    "{pre}-next i⁺ s⁺ {} = {}{pre}-ix{args}",
                    pattern(&format!("{pre}-at-{}", f.label), xs),
                    unpack("i⁺")
                ));
            }
        }
        if next.len() == 1 {
            next.push(format!("{pre}-next i⁺ s⁺ = elim [ ]"));
        }
        decl(next);
        decl(vec![
            format!("{v}record {name}{lv}{as_written} : {u} where"),
            format!("  {v}raw : std.M.Indexed.M {k} {ix_p}"),
        ]);
        decl(vec![
            format!("abbrev {v}{pre}-wrap{lv} : (i⁺ : {ix}) → std.M.Indexed.M {k} i⁺ → {r_i}"),
            format!("{pre}-wrap i⁺ m⁺ = record {{ raw = m⁺ }}"),
        ]);
        let out = format!("(std.M.Indexed.out {k} {ix_p} r⁺.raw)");
        decl(vec![
            format!("abbrev {v}{pre}-shape{lv} : {all_implicit}{r_p} → {pre}-Shape{p_names}"),
            format!("{pre}-shape {implicit_pats}r⁺ = {out}.0"),
        ]);
        for f in &fields {
            let l = &f.label;
            match &f.kind {
                FieldKind::Plain(a) => decl(vec![
                    format!("abbrev {v}{pre}-{l}{lv} : {all_implicit}{r_p} → {a}"),
                    format!("{pre}-{l} {implicit_pats}r⁺ = ({pre}-shape r⁺).{l}"),
                ]),
                FieldKind::Corecursive { dom, xs, cod, .. } => {
                    let con = pattern(&format!("{pre}-at-{l}"), xs);
                    decl(vec![
                        format!(
                            "abbrev {v}{pre}-{l}{lv} : {all_implicit}{r_p} → {}{cod}",
                            arrow_after(dom)
                        ),
                        format!(
                            "{pre}-{l} {implicit_pats}r⁺{} = {pre}-wrap ({pre}-next {ix_p} ({pre}-shape r⁺) {con}) ({out}.1 {con})",
                            xs.iter().map(|x| format!(" {x}")).collect::<String>()
                        ),
                    ]);
                }
            }
        }
        // the observations by label, so that a definition by copatterns need not know the order of the fields
        let mut sorted: Vec<&Field> = fields.iter().collect();
        sorted.sort_by(|a, b| a.label.cmp(&b.label));
        let step = format!("std.Codata.Step {k} at⁺ y⁺");
        let mut takes = String::new();
        for f in &sorted {
            let l = &f.label;
            match &f.kind {
                FieldKind::Plain(a) => {
                    takes.push_str(&format!("({l}⁺ : std.Codata.Plain ({a})) → "))
                }
                FieldKind::Corecursive { dom, cod, args, .. } => takes.push_str(&format!(
                    "({l}⁺ : {}std.Codata.Leaf at⁺ ({pre}-ix{args}) ({cod})) → ",
                    arrow_after(dom)
                )),
            }
        }
        let plain: Vec<String> = (fields.iter())
            .filter(|f| matches!(f.kind, FieldKind::Plain(_)))
            .map(|f| format!("{} = std.Codata.given {}⁺", f.label, f.label))
            .collect();
        let arms: Vec<String> = (fields.iter())
            .filter_map(|f| match &f.kind {
                FieldKind::Corecursive { xs, cod, .. } => Some(format!(
                    "{} ↦ std.Codata.arm {k} at⁺ (λ (w⁺ : {cod}). w⁺.raw) {}",
                    pattern(&format!("{pre}-at-{}", f.label), xs).trim_matches(['(', ')']),
                    pattern(&format!("{}⁺", f.label), xs)
                )),
                FieldKind::Plain(_) => None,
            })
            .collect();
        let record_lit = match plain.is_empty() {
            true => "record {}".to_string(),
            false => format!("record {{ {} }}", plain.join("; ")),
        };
        let elim = match arms.is_empty() {
            true => "elim [ ]".to_string(),
            false => format!("elim [ {} ]", arms.join(" | ")),
        };
        decl(vec![
            format!(
                "abbrev {v}{pre}-build{lvk} : {{Y⁺ : Type κ⁺}} (at⁺ : Y⁺ → {ix}) (y⁺ : Y⁺) → {}{takes}{step}",
                unpack("(at⁺ y⁺)")
            ),
            format!(
                "{pre}-build at⁺ y⁺{} = {}({record_lit}, {elim})",
                sorted
                    .iter()
                    .map(|f| format!(" {}⁺", f.label))
                    .collect::<String>(),
                unpack("(at⁺ y⁺)")
            ),
        ]);
        let steps = format!("(c⁺ : (y⁺ : Y⁺) → {step})");
        decl(vec![
            format!(
                "abbrev {v}{pre}-cofix{lvk} : {{Y⁺ : Type κ⁺}} (at⁺ : Y⁺ → {ix}) → ((y⁺ : Y⁺) → {step}) → (y⁺ : Y⁺) → {r_at}"
            ),
            format!("{pre}-cofix at⁺ c⁺ y⁺ = {pre}-wrap (at⁺ y⁺) (std.Codata.cofix {k} at⁺ c⁺ y⁺)"),
        ]);
        let unfolds = format!("(std.Codata.out-cofix {k} at⁺ c⁺ y⁺)");
        let node = format!("(t⁺ : std.Codata.Node {k} (at⁺ y⁺))");
        for f in &fields {
            let l = &f.label;
            match &f.kind {
                FieldKind::Plain(_) => decl(vec![
                    format!(
                        "{v}{pre}-{l}-law{lvk} : {{Y⁺ : Type κ⁺}} (at⁺ : Y⁺ → {ix}) {steps} (y⁺ : Y⁺) → std.Path.◌≡◌ ({pre}-{l} ({pre}-cofix at⁺ c⁺ y⁺)) (c⁺ y⁺).0.{l}"
                    ),
                    format!("{pre}-{l}-law at⁺ c⁺ y⁺ = std.Path.ap (λ {node}. t⁺.0.{l}) {unfolds}"),
                ]),
                FieldKind::Corecursive {
                    dom_plus, xs, args, ..
                } => {
                    let con = pattern(&format!("{pre}-at-{l}"), xs);
                    let xs_text = xs.iter().map(|x| format!(" {x}")).collect::<String>();
                    let ixe = format!("({pre}-ix{args})");
                    decl(vec![
                        format!(
                            "{v}{pre}-{l}-law{lvk} : {{Y⁺ : Type κ⁺}} (at⁺ : Y⁺ → {ix}) {steps} (y⁺ : Y⁺) → {}{dom_plus}std.Path.◌≡◌ ({pre}-{l} ({pre}-cofix at⁺ c⁺ y⁺){xs_text}) ({pre}-wrap {ixe} (std.Codata.resume {k} at⁺ c⁺ {ixe} ((c⁺ y⁺).1 {con})))",
                            unpack("(at⁺ y⁺)")
                        ),
                        format!(
                            "{pre}-{l}-law at⁺ c⁺ y⁺{xs_text} = {}std.Path.ap (λ {node}. {pre}-wrap {ixe} (t⁺.1 {con})) {unfolds}",
                            unpack("(at⁺ y⁺)")
                        ),
                    ]);
                }
            }
        }
        let wrapped = format!(
            "{k} (λ i⁺. {r_i}) (λ i⁺ w⁺. w⁺.raw) {pre}-wrap (λ i⁺ w⁺. std.Path.refl) (λ i⁺ a⁺ b⁺. Q⁺{} a⁺ b⁺)",
            at("i⁺")
        );
        decl(vec![
            format!(
                "{v}{pre}-coind{lvk} : (Q⁺ : {plus}{r_p} → {r_p} → Type κ⁺) → std.Codata.Coind {wrapped}"
            ),
            format!("{pre}-coind Q⁺ = std.Codata.coind_wrapped {wrapped}"),
        ]);
        Ok(indented(&lines, col))
    }

    /// The record's level parameters, as written and with `κ⁺` added: ` {ℓ}` and ` {ℓ κ⁺}`, or nothing and ` {κ⁺}`.
    fn levels(&self, levels: Option<&crate::cst::LevelParams>) -> (String, String) {
        match levels {
            Some(it) => {
                let inside = &self.src
                    [self.toks.span(it.open).end as usize..self.toks.span(it.close).start as usize];
                (
                    format!(" {}", self.slice((it.open, it.close))),
                    [" {", inside.trim(), " κ⁺}"].concat(),
                )
            }
            None => (String::new(), " {κ⁺}".to_string()),
        }
    }

    /// The parameters of a record, one by one.
    fn params(&self, binders: &[Binder]) -> Result<Vec<Place>, SyntaxError> {
        let mut out = Vec::new();
        for b in binders {
            let (b, implicit) = match b {
                Binder::Typed(b) => (b, false),
                Binder::Implicit(b) => (b, true),
                Binder::Cof { open, .. } => {
                    return Err(self.refuse(*open, Finding::CoinductiveRecordLine));
                }
            };
            let open = implicit.then(|| {
                (
                    self.written(b.open).to_string(),
                    self.written(b.close).to_string(),
                )
            });
            for n in &b.names {
                out.push(Place {
                    name: self.written(*n).to_string(),
                    ty: self.expr_text(b.ty).to_string(),
                    open: open.clone(),
                });
            }
        }
        Ok(out)
    }

    /// The fields of a coinductive record `name`, read and held to the forms that are written out.
    fn fields(&self, r: &RecordDecl, name: &str) -> Result<Vec<Field>, SyntaxError> {
        let mut labels: Vec<(TokIx, &str)> = Vec::new();
        for item in &r.fields.items {
            match item {
                FieldDecl::Field {
                    name,
                    alias,
                    opened,
                    ..
                } => {
                    if let Some(line) = opened {
                        return Err(self.refuse(line.kw, Finding::CoinductiveRecordLine));
                    }
                    labels.push((*name, self.spelled(*name)));
                    if let Some((_, alias)) = alias {
                        labels.push((*alias, self.spelled(*alias)));
                    }
                }
                FieldDecl::Fixity(f) => {
                    return Err(self.refuse(f.kw, Finding::CoinductiveRecordLine));
                }
            }
        }
        let mut out = Vec::new();
        for item in &r.fields.items {
            let FieldDecl::Field {
                name: label, ty, ..
            } = item
            else {
                continue;
            };
            let l = self.spelled(*label);
            self.not_taken(*label)?;
            if TAKEN.contains(&l) || l.starts_with("at-") || l.ends_with("-law") {
                return Err(self.refuse(*label, Finding::CoinductiveFieldNameTaken));
            }
            let span = self.cst.expr_toks(*ty);
            if let Some(t) = self.names(span).find(|t| {
                let it = self.spelled(*t);
                labels
                    .iter()
                    .any(|(at, other)| *at != *label && *other == it)
            }) {
                return Err(self.refuse(t, Finding::CoinductiveFieldMentionsAField));
            }
            let mentions =
                |(a, b): (TokIx, TokIx)| self.names((a, b)).any(|t| self.names_record(t, name));
            if !mentions(span) {
                out.push(Field {
                    label: self.written(*label).to_string(),
                    kind: FieldKind::Plain(self.expr_text(*ty).to_string()),
                });
                continue;
            }
            let other_form = || self.refuse(*label, Finding::CoinductiveFieldOfAnotherForm);
            let (doms, cod) = self.domains(*ty);
            let applied = self.applied(cod, name).ok_or_else(other_form)?;
            let (mut xs, mut plus, mut unnamed) = (Vec::new(), String::new(), 0);
            for d in &doms {
                match d {
                    Dom::Binders(bs) => {
                        for b in *bs {
                            let Binder::Typed(b) = b else {
                                return Err(other_form());
                            };
                            if mentions(self.cst.expr_toks(b.ty)) {
                                return Err(other_form());
                            }
                            let mut names = Vec::new();
                            for n in &b.names {
                                self.not_taken(*n)?;
                                let x = match self.written(*n) {
                                    "_" => {
                                        unnamed += 1;
                                        format!("a⁺{unnamed}")
                                    }
                                    it => it.to_string(),
                                };
                                names.push(x.clone());
                                xs.push(x);
                            }
                            plus.push_str(&format!(
                                "({} : {}) → ",
                                names.join(" "),
                                self.expr_text(b.ty)
                            ));
                        }
                    }
                    Dom::Type(e) => {
                        if mentions(self.cst.expr_toks(*e)) {
                            return Err(other_form());
                        }
                        unnamed += 1;
                        let x = format!("a⁺{unnamed}");
                        plus.push_str(&format!("({x} : {}) → ", self.expr_text(*e)));
                        xs.push(x);
                    }
                }
            }
            let dom = match doms.is_empty() {
                true => String::new(),
                false => {
                    let first = self.cst.expr_toks(*ty).0;
                    let cod_at = self.toks.span(self.cst.expr_toks(cod).0).start as usize;
                    let upto = &self.src[self.toks.span(first).start as usize..cod_at];
                    upto.trim_end().trim_end_matches('→').trim_end().to_string()
                }
            };
            out.push(Field {
                label: self.written(*label).to_string(),
                kind: FieldKind::Corecursive {
                    dom,
                    dom_plus: plus,
                    xs,
                    cod: self.expr_text(cod).to_string(),
                    args: applied.args,
                },
            });
        }
        Ok(out)
    }

    /// The text that a definition by copatterns stands for: `sig` with its marks, and the clauses and lines under it.
    fn copatterns(
        &self,
        whole: DeclId,
        marks: &[&'a Mark],
        sig: DeclId,
        under: &[DeclId],
    ) -> Result<String, SyntaxError> {
        let Decl::Sig {
            name, levels, ty, ..
        } = self.cst.decl(sig)
        else {
            unreachable!("a signature")
        };
        let h = self.written(*name);
        self.not_taken(*name)?;
        let col = self.toks.toks[self.cst.first_of_a_decl(whole).ix()].col;
        let w = if marks.iter().any(|m| matches!(m, Mark::Pub)) {
            "pub "
        } else {
            ""
        };
        let abbrev = marks.iter().any(|m| matches!(m, Mark::Abbreviation));
        let lv = match levels {
            Some(it) => format!(" {}", self.slice((it.open, it.close))),
            None => String::new(),
        };
        // the clauses: what stands before the field, the field, what stands after it, and the right side
        struct Clause<'c> {
            before: Vec<&'c str>,
            field: TokIx,
            after: Vec<String>,
            body: ExprId,
        }
        let mut clauses = Vec::new();
        for d in under {
            match self.cst.decl(*d) {
                Decl::Unfolding { kw, .. } => {
                    return Err(self.refuse(*kw, Finding::CopatternUnfolding));
                }
                Decl::Def { lhs, body, wh, .. } => {
                    if let Some(block) = wh {
                        return Err(self.refuse(block.kw, Finding::CopatternWhere));
                    }
                    let Expr::Seq(items) = self.cst.expr(*lhs) else {
                        unreachable!("a clause's left side")
                    };
                    let fields: Vec<usize> = (1..items.len())
                        .filter(|j| matches!(&items[*j], Item::Proj(t) if self.apart(*t)))
                        .collect();
                    let [at] = fields[..] else {
                        return Err(self.refuse(
                            self.cst.item_toks(&items[0]).0,
                            Finding::CopatternClauseOfAnotherForm,
                        ));
                    };
                    let Item::Proj(field) = items[at] else {
                        unreachable!()
                    };
                    let var = |it: &Item| match it {
                        Item::Name(t) | Item::Underscore(t) => {
                            self.not_taken(*t)?;
                            Ok(self.written(*t))
                        }
                        other => {
                            // (`f .x (c x) = …` is a dot pattern of another language as often as a copattern)
                            let mut e = self.refuse(
                                self.cst.item_toks(other).0,
                                Finding::CopatternArgumentNotAVariable,
                            );
                            crate::parse::noting_a_slip_of_form(&mut e, Slip::Copattern);
                            Err(e)
                        }
                    };
                    let before = items[1..at]
                        .iter()
                        .map(var)
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut after = Vec::new();
                    for (j, it) in items[at + 1..].iter().enumerate() {
                        after.push(match var(it)? {
                            "_" => format!("b⁺{}", j + 1),
                            x => x.to_string(),
                        });
                    }
                    clauses.push(Clause {
                        before,
                        field,
                        after,
                        body: *body,
                    });
                }
                _ => unreachable!("a clause or an unfolding line"),
            }
        }
        let first = &clauses[0];
        if let Some(c) = clauses
            .iter()
            .find(|c| c.before.len() != first.before.len())
        {
            return Err(self.refuse(c.field, Finding::CopatternClausesDisagree));
        }
        let label = |c: &Clause<'_>| self.spelled(c.field).trim_start_matches('.').to_string();
        for (j, c) in clauses.iter().enumerate() {
            if clauses[..j].iter().any(|o| label(o) == label(c)) {
                return Err(self.refuse(c.field, Finding::CopatternFieldTwice));
            }
        }
        // the seed: the leading places of the signature up to the k-th explicit one
        let k = first.before.len();
        let signature = || self.refuse(*name, Finding::CopatternSignature);
        let (doms, cod) = self.domains(*ty);
        let (mut seed, mut explicit, mut unnamed, mut used) = (Vec::new(), 0, 0, 0);
        for d in &doms {
            let has_explicit = match d {
                Dom::Binders(bs) => bs.iter().any(|b| matches!(b, Binder::Typed(_))),
                Dom::Type(_) => true,
            };
            if explicit == k && has_explicit {
                break;
            }
            match d {
                Dom::Binders(bs) => {
                    for b in *bs {
                        let (b, implicit) = match b {
                            Binder::Typed(b) => (b, false),
                            Binder::Implicit(b) if self.written(b.open) == "{" => (b, true),
                            _ => return Err(signature()),
                        };
                        for n in &b.names {
                            self.not_taken(*n)?;
                            let x = match self.written(*n) {
                                "_" => {
                                    unnamed += 1;
                                    format!("a⁺{unnamed}")
                                }
                                it => it.to_string(),
                            };
                            seed.push(Place {
                                name: x,
                                ty: self.expr_text(b.ty).to_string(),
                                open: implicit.then(|| ("{".to_string(), "}".to_string())),
                            });
                            explicit += usize::from(!implicit);
                        }
                    }
                }
                Dom::Type(e) => {
                    unnamed += 1;
                    seed.push(Place {
                        name: format!("a⁺{unnamed}"),
                        ty: self.expr_text(*e).to_string(),
                        open: None,
                    });
                    explicit += 1;
                }
            }
            used += 1;
        }
        if explicit != k || used != doms.len() {
            return Err(signature());
        }
        // the record: one of this file's, else what the codomain reads as
        let records = self.coinductive();
        let found = (records.iter()).find_map(|(n, r)| Some((*n, *r, self.applied(cod, n)?)));
        let (record, applied) = match found {
            Some((n, r, a)) => (Some((n, r)), a),
            None => {
                let guess = self.record_named_in(cod);
                let a = guess.and_then(|n| Some((self.applied(cod, &n)?, n)));
                match a {
                    Some((_, n)) if self.declared_otherwise(&n) => {
                        return Err(self.no_record(first.field));
                    }
                    Some((a, _)) => (None, a),
                    None => return Err(self.no_record(first.field)),
                }
            }
        };
        if let Some((n, r)) = record {
            let fields: Vec<&str> = (r.fields.items.iter())
                .filter_map(|it| match it {
                    FieldDecl::Field { name, .. } => Some(self.spelled(*name)),
                    _ => None,
                })
                .collect();
            if let Some(c) = clauses
                .iter()
                .find(|c| !fields.contains(&label(c).as_str()))
            {
                return Err(self.refuse(c.field, Finding::CopatternOfNoField));
            }
            if let Some(f) = fields
                .iter()
                .find(|f| !clauses.iter().any(|c| label(c) == **f))
            {
                return Err(self.refuse(
                    *name,
                    Finding::CopatternFieldMissing {
                        field: crate::parse::quoted_text(f.to_string()),
                    },
                ));
            }
            let _ = n;
        }
        let pre = applied.pre;
        let kk = format!("{pre}-S {pre}-P {pre}-next");
        // what each right side is: a call of `h`, the whole side, or a value that names `h` nowhere
        for c in &clauses {
            let (a, b) = self.cst.expr_toks(c.body);
            let lead = match self.cst.expr(c.body) {
                Expr::Seq(items) if matches!(items.first(), Some(Item::Name(t)) if self.spelled(*t) == self.spelled(*name)) => {
                    Some(a)
                }
                _ => None,
            };
            if let Some(t) = self
                .names((a, b))
                .find(|t| Some(*t) != lead && self.spelled(*t) == self.spelled(*name))
            {
                return Err(self.refuse(t, Finding::CopatternNotGuarded));
            }
        }
        let ty_y = ix_type(&seed);
        let unpack_seed = (seed.iter().enumerate())
            .map(|(j, p)| format!("let {} = y⁺.{j} in ", p.name))
            .collect::<String>();
        let at = format!("(λ (y⁺ : {ty_y}). {unpack_seed}{pre}-ix{})", applied.args);
        let ytup = tuple(seed.iter().map(|p| p.name.clone()));
        let seed_text = match seed.is_empty() {
            true => String::new(),
            false => format!("{} → ", groups(&seed, None).join(" ")),
        };
        let pats = (seed.iter())
            .map(|p| match p.open {
                Some(_) => ["{", &p.name, "}"].concat(),
                None => p.name.clone(),
            })
            .collect::<Vec<_>>()
            .join(" ");
        let pats_sp = if pats.is_empty() {
            String::new()
        } else {
            format!(" {pats}")
        };
        let h_y = std::iter::once(h.to_string())
            .chain(seed.iter().map(|p| match p.open {
                Some(_) => ["{", &p.name, " = ", &p.name, "}"].concat(),
                None => p.name.clone(),
            }))
            .collect::<Vec<_>>()
            .join(" ");
        let explicit_places: Vec<usize> = (0..seed.len())
            .filter(|j| seed[*j].open.is_none())
            .collect();
        let bind = |c: &Clause<'_>, of: &dyn Fn(usize) -> String| {
            (c.before.iter().zip(&explicit_places))
                .filter(|(q, _)| **q != "_")
                .map(|(q, j)| format!("let {q} = {} in ", of(*j)))
                .collect::<String>()
        };
        // the seed of a call: each place's argument, by its order or its name
        let call = |c: &Clause<'_>| -> Result<Option<String>, SyntaxError> {
            let Expr::Seq(items) = self.cst.expr(c.body) else {
                return Ok(None);
            };
            if !matches!(items.first(), Some(Item::Name(t)) if self.spelled(*t) == self.spelled(*name))
            {
                return Ok(None);
            }
            let mut given = items[1..]
                .iter()
                .filter(|it| !matches!(it, Item::NamedArg { .. }));
            let mut out = Vec::new();
            for p in &seed {
                out.push(match p.open {
                    Some(_) => (items.iter())
                        .find_map(|it| match it {
                            Item::NamedArg { name, val, .. } if self.spelled(*name) == p.name => {
                                Some(format!("({})", self.expr_text(*val)))
                            }
                            _ => None,
                        })
                        .unwrap_or_else(|| "_".to_string()),
                    None => {
                        let it = given.next().ok_or_else(|| {
                            self.refuse(
                                self.cst.item_toks(&items[0]).0,
                                Finding::CopatternNotGuarded,
                            )
                        })?;
                        format!("({})", self.slice(self.cst.item_toks(it)))
                    }
                });
            }
            if given.next().is_some() {
                return Err(self.refuse(
                    self.cst.item_toks(&items[0]).0,
                    Finding::CopatternNotGuarded,
                ));
            }
            Ok(Some(tuple(out.into_iter())))
        };
        let mut sorted: Vec<&Clause<'_>> = clauses.iter().collect();
        sorted.sort_by_key(|c| label(c));
        let mut args = String::new();
        for c in &sorted {
            let lam = match c.after.is_empty() {
                true => String::new(),
                false => format!("λ {}. ", c.after.join(" ")),
            };
            let of_y = |j: usize| format!("y⁺.{j}");
            let side = match call(c)? {
                Some(sigma) => format!("std.Codata.again {at} {sigma}"),
                None => format!("std.Codata.value ({})", self.expr_text(c.body)),
            };
            args.push_str(&format!(" ({}{lam}{side})", bind(c, &of_y)));
        }
        let mut lines: Vec<String> = Vec::new();
        let mut decl = |it: Vec<String>| {
            if !lines.is_empty() {
                lines.push(String::new());
            }
            lines.extend(it);
        };
        decl(vec![
            format!("abbrev {w}{h}-step{lv} : (y⁺ : {ty_y}) → std.Codata.Step {kk} {at} y⁺"),
            format!("{h}-step y⁺ = {pre}-build {at} y⁺{args}"),
        ]);
        decl(vec![
            self.slice((
                self.cst.first_of_a_decl(whole),
                self.cst.last_of_a_decl(whole),
            ))
            .to_string(),
            format!("{h}{pats_sp} = {pre}-cofix {at} {h}-step {ytup}"),
        ]);
        decl(vec![
            format!("{w}{h}-unfold{lv} : {seed_text}std.Codata.Unfolds {kk} {at} {h}-step {ytup}"),
            format!("{h}-unfold{pats_sp} = std.Codata.out-cofix {kk} {at} {h}-step {ytup}"),
        ]);
        for c in &clauses {
            let (a, b) = self.cst.expr_toks(c.body);
            if (a.0..=b.0).any(|t| {
                matches!(
                    self.toks.toks[t as usize].kind,
                    TokKind::Hole | TokKind::NamedHole | TokKind::HoleOpen
                )
            }) {
                continue;
            }
            let l = label(c);
            let of_name = |j: usize| seed[j].name.clone();
            let xs = c.after.iter().map(|x| format!(" {x}")).collect::<String>();
            let pi = c
                .after
                .iter()
                .map(|x| format!("({x} : _) → "))
                .collect::<String>();
            let law = format!("{pre}-{l}-law {at} {h}-step {ytup}{xs}");
            let mut it = vec![format!(
                "{w}{h}-{l}{lv} : {seed_text}{}{pi}std.Path.◌≡◌ ({pre}-{l} ({h_y}){xs}) ({})",
                bind(c, &of_name),
                self.expr_text(c.body)
            )];
            if !abbrev {
                it.push(format!("unfolding {h}"));
            }
            it.push(match call(c)? {
                None => format!("{h}-{l}{pats_sp}{xs} = {law}"),
                Some(sigma) => format!(
                    "{h}-{l}{pats_sp}{xs} = {}std.Path.◌∙◌ ({law}) (std.Path.ap ({pre}-wrap _) (std.Codata.resume-call {kk} {at} {h}-step {sigma}))",
                    bind(c, &of_name)
                ),
            });
            decl(it);
        }
        Ok(indented(&lines, col))
    }

    /// The name of the record that a codomain applies, by its look: an operator's name between two arguments, else the first name.
    fn record_named_in(&self, e: ExprId) -> Option<std::borrow::Cow<'a, str>> {
        let Expr::Seq(items) = self.cst.expr(e) else {
            return None;
        };
        let symbol = |it: &Item| match it {
            Item::Name(t) if !self.spelled(*t).chars().any(char::is_alphanumeric) => Some(*t),
            _ => None,
        };
        if items.len() >= 3
            && let Some(t) = items[1..items.len() - 1].iter().find_map(symbol)
        {
            return Some(format!("◌{}◌", self.spelled(t)).into());
        }
        match items.first()? {
            Item::Name(t) | Item::QName(t) => Some(self.spelled(*t).into()),
            _ => None,
        }
    }

    fn no_record(&self, field: TokIx) -> SyntaxError {
        let mut e = self.refuse(field, Finding::CopatternOfNoCoinductiveRecord);
        crate::parse::noting_a_slip_of_form(&mut e, Slip::Copattern);
        e
    }
}

/// The first and last tokens of a binder group.
fn binder_toks(b: &Binder) -> (TokIx, TokIx) {
    match b {
        Binder::Typed(b) | Binder::Implicit(b) => (b.open, b.close),
        Binder::Cof { open, close, .. } => (*open, *close),
    }
}

/// A name with its holes left out: the stem of the names of what a record is built from.
fn stem(name: &str) -> String {
    name.replace('◌', "")
}

/// `((x : A) × … × Unit {0})`, or `Unit {0}` for no place.
fn ix_type(places: &[Place]) -> String {
    match places.is_empty() {
        true => "Unit {0}".to_string(),
        false => format!(
            "({} × Unit {{0}})",
            (places.iter())
                .map(|p| format!("({} : {})", p.name, p.ty))
                .collect::<Vec<_>>()
                .join(" × ")
        ),
    }
}

/// `(a, b, tt)`, or `tt` for none.
fn tuple(items: impl Iterator<Item = String>) -> String {
    let items: Vec<String> = items.collect();
    match items.is_empty() {
        true => "tt".to_string(),
        false => format!("({}, tt)", items.join(", ")),
    }
}

/// Each place as a group of its own: in its own brackets, or in `brackets` if they are given.
fn groups(places: &[Place], brackets: Option<(&str, &str)>) -> Vec<String> {
    (places.iter())
        .map(|p| {
            let (open, close) = match (brackets, &p.open) {
                (Some(it), _) => it,
                (None, Some((open, close))) => (open.as_str(), close.as_str()),
                (None, None) => ("(", ")"),
            };
            format!("{open}{} : {}{close}", p.name, p.ty)
        })
        .collect()
}

/// The groups and an arrow after them: `(x : A) (y : B) → `, or nothing.
fn arrowed(groups: &[String]) -> String {
    match groups.is_empty() {
        true => String::new(),
        false => format!("{} → ", groups.join(" ")),
    }
}

/// The groups with a space before them, or nothing.
fn spaced(groups: &[String]) -> String {
    groups.iter().map(|g| format!(" {g}")).collect()
}

/// `dom → `, or nothing for no domain.
fn arrow_after(dom: &str) -> String {
    match dom.is_empty() {
        true => String::new(),
        false => format!("{dom} → "),
    }
}

/// A constructor applied to variables: `c`, or `(c x y)`.
fn pattern(con: &str, xs: &[String]) -> String {
    match xs.is_empty() {
        true => con.to_string(),
        false => format!("({con} {})", xs.join(" ")),
    }
}

/// The lines, the first where the declaration began and the others at its column; a blank line has no spaces.
fn indented(lines: &[String], col: u32) -> String {
    let indent = " ".repeat(col as usize);
    let mut out = String::new();
    for (k, line) in lines.iter().enumerate() {
        if k > 0 {
            out.push('\n');
            if !line.is_empty() {
                out.push_str(&indent);
            }
        }
        out.push_str(line);
    }
    out
}
