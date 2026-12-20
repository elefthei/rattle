// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `std.M`, the M-type of a container, seen from another library: through the built binary, over the real
//! `lib`. A client has its operations and lemmas, and cannot unfold the construction. The texts are the files of
//! `tests/m_types/`. (They are no fixture library: the oracles that run over `fixtures/surface/libraries/` copy each tree by itself.)

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// A module of the scratch library, and what `antt report` is to say of it.
struct Module {
    name: &'static str,
    text: &'static str,
    /// the kind of the refusal that ends the file before any declaration is read, if one does
    stopped: Option<&'static str>,
    declarations: usize,
    /// each declaration that is not admitted, with its first error's kind
    not_admitted: &'static [(&'static str, &'static str)],
}

/// Three clients that are admitted by the interface alone, then seven texts that are refused; then codata, which a file is read with
/// written out, one text that writes it out by hand, and a module with codata that another imports. Each file's first lines say what it
/// shows.
const MODULES: [Module; 16] = [
    Module {
        name: "Stream",
        text: include_str!("m_types/Stream.antt"),
        stopped: None,
        declarations: 19,
        not_admitted: &[],
    },
    Module {
        name: "Held",
        text: include_str!("m_types/Held.antt"),
        stopped: None,
        declarations: 39,
        not_admitted: &[],
    },
    Module {
        name: "Indexed",
        text: include_str!("m_types/Indexed.antt"),
        stopped: None,
        declarations: 15,
        not_admitted: &[],
    },
    Module {
        name: "OutHoldIsNoRefl",
        text: include_str!("m_types/OutHoldIsNoRefl.antt"),
        stopped: None,
        declarations: 1,
        not_admitted: &[("out-hold-refl", "TypeMismatch")],
    },
    Module {
        name: "LooksInside",
        text: include_str!("m_types/LooksInside.antt"),
        stopped: None,
        declarations: 2,
        not_admitted: &[("unfolds", "Scope"), ("reads", "ExpectedRecord")],
    },
    Module {
        name: "NamesTheConstruction",
        text: include_str!("m_types/NamesTheConstruction.antt"),
        stopped: Some("Scope"),
        declarations: 0,
        not_admitted: &[],
    },
    Module {
        name: "WrongStop",
        text: include_str!("m_types/WrongStop.antt"),
        stopped: None,
        declarations: 2,
        not_admitted: &[("wrong", "TypeMismatch")],
    },
    Module {
        name: "WrongSystem",
        text: include_str!("m_types/WrongSystem.antt"),
        stopped: None,
        declarations: 2,
        not_admitted: &[("wrong", "TypeMismatch")],
    },
    Module {
        name: "OneSquareTwice",
        text: include_str!("m_types/OneSquareTwice.antt"),
        stopped: None,
        declarations: 1,
        not_admitted: &[("one-sided", "TypeMismatch")],
    },
    Module {
        name: "WrongChild",
        text: include_str!("m_types/WrongChild.antt"),
        stopped: None,
        declarations: 1,
        not_admitted: &[("wrong-child", "TypeMismatch")],
    },
    Module {
        name: "Codata",
        text: include_str!("m_types/Codata.antt"),
        stopped: None,
        declarations: 43,
        not_admitted: &[],
    },
    Module {
        name: "CodataByHand",
        text: include_str!("m_types/CodataByHand.antt"),
        stopped: None,
        declarations: 43,
        not_admitted: &[],
    },
    Module {
        name: "EvenDoubles",
        text: include_str!("m_types/EvenDoubles.antt"),
        stopped: None,
        declarations: 45,
        not_admitted: &[],
    },
    Module {
        name: "CopatternCallInAPlainField",
        text: include_str!("m_types/CopatternCallInAPlainField.antt"),
        stopped: None,
        declarations: 21,
        not_admitted: &[
            ("loop-step", "TypeMismatch"),
            ("loop", "DependsOnUnadmitted"),
            ("loop-unfold", "DependsOnUnadmitted"),
            ("loop-head", "DependsOnUnadmitted"),
            ("loop-tail", "DependsOnUnadmitted"),
        ],
    },
    Module {
        name: "CodataShared",
        text: include_str!("m_types/CodataShared.antt"),
        stopped: None,
        declarations: 21,
        not_admitted: &[],
    },
    Module {
        name: "CodataClient",
        text: include_str!("m_types/CodataClient.antt"),
        stopped: None,
        declarations: 1,
        not_admitted: &[],
    },
];

#[test]
fn clients_go_by_the_interface_alone_and_the_controls_are_refused() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    // a project of its own beside the library
    let dir =
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("m-types-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let project = format!(
        r#"{{ "name": "scratch", "mounts": {{ "std": "{}" }} }}"#,
        root.join("lib").display(),
    );
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    let mods: String = (MODULES.iter())
        .map(|m| format!("mod {}\n", m.name))
        .collect();
    std::fs::write(dir.join("src/Lib.antt"), mods).unwrap();
    for m in &MODULES {
        std::fs::write(dir.join(format!("src/{}.antt", m.name)), m.text).unwrap();
    }
    for m in &MODULES {
        // (one cache for them all: the library's modules are elaborated once)
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .arg("report")
            .arg(dir.join(format!("src/{}.antt", m.name)))
            .output()
            .expect("antt runs");
        let report: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("a report is JSON");
        let declarations = report["declarations"].as_array().expect("declarations");
        let not_admitted: Vec<(&str, &str)> = (declarations.iter())
            .filter(|d| d["status"] != "admitted")
            .map(|d| {
                let whole = d["name"].as_str().expect("a name");
                let kind = d["errors"][0]["kind"].as_str().unwrap_or("no error");
                (whole.rsplit('.').next().unwrap(), kind)
            })
            .collect();
        assert_eq!(
            (
                report["stopped"]["kind"].as_str(),
                declarations.len(),
                &not_admitted[..]
            ),
            (m.stopped, m.declarations, m.not_admitted),
            "{}",
            m.name
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A clause of a definition by copatterns that changes is seen by what uses its law, through the cache as without it: `second` holds of
/// `nats n .head = n`, and not once the clause says `suc n`.
#[test]
fn a_changed_clause_is_seen_through_the_cache() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("m-types-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let project = format!(
        r#"{{ "name": "scratch", "mounts": {{ "std": "{}" }} }}"#,
        root.join("lib").display(),
    );
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("src/Lib.antt"), "mod Codata\n").unwrap();
    let refused = |cached: bool| {
        let mut run = Command::new(common::antt_program());
        run.env("ANTT_CACHE_DIR", dir.join("cache")).arg("report");
        if !cached {
            run.arg("--no-cache");
        }
        let out = run
            .arg(dir.join("src/Codata.antt"))
            .output()
            .expect("antt runs");
        let report: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("a report is JSON");
        let declarations = report["declarations"].as_array().expect("declarations");
        (declarations.iter())
            .filter(|d| d["status"] != "admitted")
            .map(|d| {
                d["name"]
                    .as_str()
                    .expect("a name")
                    .rsplit('.')
                    .next()
                    .unwrap()
                    .to_string()
            })
            .collect::<Vec<_>>()
    };
    let text = include_str!("m_types/Codata.antt");
    std::fs::write(dir.join("src/Codata.antt"), text).unwrap();
    assert_eq!(refused(true), Vec::<String>::new());
    let changed = text.replace("nats n .head = n", "nats n .head = suc n");
    assert_ne!(changed, text);
    std::fs::write(dir.join("src/Codata.antt"), &changed).unwrap();
    assert_eq!(refused(true), ["second"]);
    assert_eq!(refused(false), ["second"]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// An error is placed in the text as written: one in what a declaration is written out as at the declaration's first line, and one
/// after codata at its own line.
#[test]
fn places_are_those_of_the_text_as_written() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("m-types-lines-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let project = format!(
        r#"{{ "name": "scratch", "mounts": {{ "std": "{}" }} }}"#,
        root.join("lib").display(),
    );
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("src/Lib.antt"), "mod Lines\n").unwrap();
    let text =
        include_str!("m_types/Codata.antt").replace("nats n .head = n", "nats n .head = refl");
    // (lines 27 and 28)
    let text = text + "\nwrong : ℕ\nwrong = refl\n";
    std::fs::write(dir.join("src/Lines.antt"), text).unwrap();
    let out = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", dir.join("cache"))
        .current_dir(&dir)
        .args(["check", "src/Lines.antt"])
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lines: Vec<usize> = (said.split("Lines.antt:").skip(1))
        .filter_map(|rest| rest.split(':').next()?.parse().ok())
        .collect();
    assert!(lines.contains(&11), "{lines:?}\n{said}");
    assert!(
        lines.contains(&27) || lines.contains(&28),
        "{lines:?}\n{said}"
    );
    assert!(lines.iter().all(|&l| l <= 28), "{lines:?}\n{said}");
    let _ = std::fs::remove_dir_all(&dir);
}
