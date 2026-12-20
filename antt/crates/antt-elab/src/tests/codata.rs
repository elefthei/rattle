// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Codata by copatterns ([`crate::codata`]): what a `coinductive record` and a definition by copatterns are written out as, and that a text
//! without either is read as it was.

use antt_terms::StackBudget;

/// The text as written, read with no sugar written out.
fn raw(src: &str) -> (crate::token::Tokens, crate::cst::Cst) {
    let lexed = crate::token::lex_with(src, crate::token::Guests::none_on(StackBudget::UNLIMITED))
        .expect("it lexes");
    let toks = crate::layout::layout_raw(src, lexed).expect("it is laid out");
    let cst = crate::parse::parse(src, &toks, StackBudget::UNLIMITED).expect("it parses");
    (toks, cst)
}

#[test]
fn codata_is_written_out_as_the_text_by_hand() {
    let src = include_str!("../../../antt/tests/m_types/Codata.antt");
    let by_hand = include_str!("../../../antt/tests/m_types/CodataByHand.antt");
    let (toks, cst) = raw(src);
    let (text, regions) = (crate::codata::expand_text(src, &toks, &cst))
        .expect("it is of the forms written out")
        .expect("it has codata");
    assert_eq!(regions.len(), 4);
    if text != by_hand {
        let at = std::env::temp_dir().join("CodataExpanded.antt");
        std::fs::write(&at, &text).expect("written");
        panic!(
            "the expansion differs from CodataByHand.antt; it is at {}",
            at.display()
        );
    }
}

/// Each negative control that `antt expand` refuses, with the code of its finding.
#[test]
fn codata_of_another_form_is_refused_by_its_finding() {
    let controls = [
        (
            include_str!("../../../antt/tests/m_types/CodataNested.antt"),
            "coinductive-field-of-another-form",
        ),
        (
            include_str!("../../../antt/tests/m_types/CodataDependent.antt"),
            "coinductive-field-mentions-a-field",
        ),
        (
            include_str!("../../../antt/tests/m_types/CopatternUnguarded.antt"),
            "copattern-not-guarded",
        ),
        (
            include_str!("../../../antt/tests/m_types/CopatternOfARecord.antt"),
            "copattern-of-no-coinductive-record",
        ),
        (
            include_str!("../../../antt/tests/m_types/CopatternFieldMissing.antt"),
            "copattern-field-missing",
        ),
    ];
    for (src, code) in controls {
        let e = crate::codata::expand(src, StackBudget::UNLIMITED).expect_err(code);
        assert_eq!(
            e.message.matter().map(|it| it.code()),
            Some(code),
            "{}",
            e.message
        );
    }
    // (a call in a plain field is written out, and refused by the type checker)
    let call = include_str!("../../../antt/tests/m_types/CopatternCallInAPlainField.antt");
    assert!(
        crate::codata::expand(call, StackBudget::UNLIMITED)
            .expect("written out")
            .is_some()
    );
}

/// A check of the text as written refuses codata, and names the command that writes it out; a refusal of codata that cannot be written
/// out says why.
#[test]
fn codata_that_is_not_written_out_is_refused() {
    let src = include_str!("../../../antt/tests/m_types/Codata.antt");
    let e = crate::parse_file(src, StackBudget::UNLIMITED).expect_err("refused");
    let code = |e: &crate::error::SyntaxError| e.message.matter().map(|it| it.code().to_string());
    assert_eq!(code(&e).as_deref(), Some("codata-not-written-out"));
    let why = crate::codata::said_why(e, src, StackBudget::UNLIMITED);
    assert_eq!(code(&why).as_deref(), Some("codata-not-written-out"));
    let missing = include_str!("../../../antt/tests/m_types/CopatternFieldMissing.antt");
    let e = crate::parse_file(missing, StackBudget::UNLIMITED).expect_err("refused");
    let why = crate::codata::said_why(e, missing, StackBudget::UNLIMITED);
    assert_eq!(code(&why).as_deref(), Some("copattern-field-missing"));
}

/// A file's text is read with its codata written out, and a line of what a declaration is written out as is counted as the
/// declaration's first line as written.
#[test]
fn a_text_is_read_with_its_codata_written_out() {
    let src = include_str!("../../../antt/tests/m_types/Codata.antt");
    let by_hand = include_str!("../../../antt/tests/m_types/CodataByHand.antt");
    let out = crate::written_out(src).expect("it is of the forms written out");
    assert!(out.as_deref() == Some(by_hand), "{out:?}");
    assert!(matches!(
        crate::written_out("f : ℕ → ℕ\nf n = n\n"),
        Ok(None)
    ));
    let lines = crate::span::LineMap::new(by_hand);
    let line = |off: usize| lines.line_col(by_hand, off as u32).0;
    assert_eq!(line(by_hand.find("record Stream-Shape").expect("there")), 7);
    assert_eq!(line(by_hand.find("\nsecond : ").expect("there") + 1), 15);
}

#[test]
fn codata_leaves_a_text_without_it_as_it_was() {
    // (some texts nest deeper than a test thread's stack lets the parser follow)
    let big = std::thread::Builder::new().stack_size(1 << 30);
    big.spawn(each_text_is_read_as_it_was)
        .expect("a thread")
        .join()
        .expect("it holds");
}

fn each_text_is_read_as_it_was() {
    let antt = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    let mut dirs = vec![antt.join("lib"), antt.join("fixtures/surface/accept")];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).expect("a folder").flatten() {
            let p = entry.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "antt") {
                files.push(p);
            }
        }
    }
    assert!(files.len() > 100);
    for p in files {
        let src = std::fs::read_to_string(&p).expect("a text");
        let Ok((toks, cst)) = crate::parse_file(&src, StackBudget::UNLIMITED) else {
            continue;
        };
        let (old_toks, old_cst) = raw(&src);
        assert_eq!(
            crate::codata::expand(&src, StackBudget::UNLIMITED),
            Ok(None),
            "{}",
            p.display()
        );
        assert_eq!(toks.toks, old_toks.toks, "{}", p.display());
        assert_eq!(
            format!("{cst:?}"),
            format!("{old_cst:?}"),
            "{}",
            p.display()
        );
    }
}
