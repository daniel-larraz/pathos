//! The witnesses of daniel-larraz/pathos#1, and the like, run through the
//! `pathos` binary: proofs whose verdict once differed from logos's (at
//! `LOGOS_REV`). Each file is read as it is, byte for byte: some hold raw
//! tabs, line feeds, carriage returns, control characters and UTF-8 inside
//! string literals or quoted symbols (`.gitattributes` keeps them so).
//!
//! - `str-*`: a string literal keeps every character, as in logos, where
//!   Ethos refuses those outside printable ASCII (until cvc5/ethos#309, it
//!   dropped a raw tab, line feed or carriage return).
//! - `var-*`: so does the name of a bound variable: `|a<tab>b|` and `ab`
//!   are different variables (in Ethos too since #309; before, they were
//!   one).
//! - `s2a`: a sort constructor of arity 2 applied is a sort, as in logos.
//! - `capture-*`: a macro argument that a binder would capture is refused,
//!   with a parse error and no verdict, as in logos (cvc5/logos#552);
//!   Ethos, and `pathos` before, captured it and found the refutations of
//!   these satisfiable assumptions `correct`. Those that do not capture
//!   are read as before. Since cvc5/ethos#315 a proof has no `eo::`
//!   symbols, so they write `(@var "x" Int)`, CPC's macro, for what was
//!   `(eo::var "x" Int)`.
//! - `let-proof`: since cvc5/ethos#313, `let` is not read in a proof, by
//!   Ethos or `pathos`: it is an unknown symbol, with Ethos's note. This
//!   is the proof that the witness `capture-let` was, whose `let` captured.
//!   `let` is read only in reference files, which `pathos` does not read;
//!   the witnesses of `let` and capture that were here are cases of
//!   `crates/pathos-elab/tests/capture.rs`, read as reference files.
//! - `eo-proof`: since cvc5/ethos#315, the `eo::` symbols are not read in
//!   a proof, by Ethos or `pathos`: `eo::ite` is the unknown symbol `eo`,
//!   with Ethos's note. This is the proof that the witness
//!   `capture-def-ite-binder` was, whose macro captured through an
//!   `eo::ite` choosing a binder; that case is in
//!   `crates/pathos-elab/tests/capture.rs`, with the macro in a signature.
//! - `command-*`: a declaration with attributes (a binder the proof
//!   declares) is refused, as in logos, which does not read these. A
//!   program, or a proof rule, which captures as `define` did, is refused
//!   with Ethos's message since cvc5/ethos#315: `program` and
//!   `declare-rule` are commands only in signatures.
//! - `requires-*`: a step whose rule's requirements fail is `incorrect`,
//!   as in logos: the front end reads the rules without their
//!   `:requires` (`skip_requires`) and the compiled checker checks them.
//!   `pathos` stopped at such a step, without a stated conclusion, with
//!   the interpreter's error (`A step of rule aci_norm failed to check`)
//!   and no verdict, as Ethos does. `requires-met` is the step with its
//!   requirements met.

use std::path::Path;
use std::process::Command;

/// Each witness with the verdict `pathos` gives, which is logos's.
const WITNESSES: &[(&str, &str)] = &[
    ("str-tab.cpc", "incorrect"),
    ("str-nl.cpc", "incorrect"),
    ("str-cr.cpc", "incorrect"),
    ("str-ctrl.cpc", "incorrect"),
    ("str-tab-escaped.cpc", "incorrect"),
    ("str-utf8.cpc", "incorrect"),
    ("str-utf8-escaped.cpc", "correct"),
    ("var-tab.cpc", "incorrect"),
    ("var-utf8.cpc", "incorrect"),
    ("s2a.cpc", "correct"),
    ("let-proof.cpc", LET),
    ("eo-proof.cpc", EO),
    ("capture-def.cpc", REFUSED),
    ("capture-def-bv.cpc", REFUSED),
    ("capture-def-as.cpc", REFUSED),
    ("capture-def-closed.cpc", "correct"),
    ("capture-def-param-binder.cpc", REFUSED),
    ("capture-def-param-binder-indexed.cpc", REFUSED),
    ("capture-def-param-binder-applied.cpc", REFUSED),
    ("capture-def-param-binder-macro.cpc", REFUSED),
    ("capture-def-param-nonbinder.cpc", "correct"),
    ("capture-def-param-nonbinder-closed.cpc", "correct"),
    ("command-program.cpc", SIGNATURE),
    ("command-declare-rule.cpc", SIGNATURE),
    ("command-binder-declared.cpc", COMMAND),
    ("requires-failed.cpc", "incorrect"),
    ("requires-met.cpc", "correct"),
];

/// No verdict: the front end refuses the proof, since reading it would
/// capture a variable.
const REFUSED: &str = "refused";

/// No verdict: the proof uses a command, or an attribute, that logos does
/// not read (`logos_commands`).
const COMMAND: &str = "command";

/// No verdict: the proof uses `let`, which is not read in proofs.
const LET: &str = "let";

/// No verdict: the proof uses an `eo::` symbol, which is not read in
/// proofs.
const EO: &str = "eo";

/// No verdict: the proof uses a command that is read only in signatures.
const SIGNATURE: &str = "signature";

#[test]
fn the_witnesses_get_their_verdicts() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/witnesses");
    for &(file, expected) in WITNESSES {
        let out = Command::new(env!("CARGO_BIN_EXE_pathos"))
            .arg(dir.join(file))
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        if [REFUSED, COMMAND, LET, EO, SIGNATURE].contains(&expected) {
            let why = match expected {
                REFUSED => "would be captured",
                COMMAND => "logos",
                LET => {
                    ":1.39: Could not find symbol let. Note that let is not supported in proofs."
                }
                EO => {
                    ":1.34: Could not find symbol eo. Note that Eunoia builtin symbols (eo::) are \
                     not supported in proofs."
                }
                _ => "is only supported in signatures, which can be included in proofs via include",
            };
            assert_eq!(stdout, "", "{file}");
            assert!(stderr.contains(why), "{file}: {stderr}");
            assert_eq!(out.status.code(), Some(1), "{file}");
            continue;
        }
        assert_eq!(
            stdout.trim_end_matches(['\n', '\r']),
            expected,
            "{file}: {stderr}"
        );
        let status = match expected {
            "correct" => 0,
            "incorrect" => 1,
            _ => 2,
        };
        assert_eq!(out.status.code(), Some(status), "{file}");
    }
}

/// Every witness file is listed above.
#[test]
fn every_witness_is_run() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/witnesses");
    let mut files: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|f| f.ends_with(".cpc"))
        .collect();
    files.sort();
    let mut listed: Vec<String> = WITNESSES.iter().map(|(f, _)| f.to_string()).collect();
    listed.sort();
    assert_eq!(files, listed);
}

/// `--explain` names the step whose requirements fail.
#[test]
fn explain_names_the_step_whose_requirements_fail() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/witnesses");
    let out = Command::new(env!("CARGO_BIN_EXE_pathos"))
        .arg("--explain")
        .arg(dir.join("requires-failed.cpc"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        stdout.trim_end_matches(['\n', '\r']),
        "incorrect",
        "{stderr}"
    );
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr.contains("the checker does not accept the step @p1 (rule aci_norm)"),
        "{stderr}"
    );
}
