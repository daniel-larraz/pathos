//! End-to-end checks of small inputs. The expected messages and warnings are
//! what the reference Ethos binary prints for the same input in a file named
//! `t.eo` (see docs/history/brief.md, "The reference"), without the final newline
//! that the binary adds.

use std::cell::RefCell;
use std::rc::Rc;

use pathos_check::Options;
use pathos_elab::{Parser, State};

struct Run {
    /// `Ok(true)` if a rule marked `:sorry` was used, or the error text.
    result: Result<bool, String>,
    warnings: Vec<String>,
    stdout: Vec<String>,
}

fn run_as(input: &str, is_signature: bool, is_reference: bool) -> Run {
    let warnings = Rc::new(RefCell::new(Vec::new()));
    let stdout = Rc::new(RefCell::new(Vec::new()));
    let (w, o) = (warnings.clone(), stdout.clone());
    let mut st = State::new(
        Options::default(),
        Box::new(move |l| w.borrow_mut().push(l.to_string())),
        Box::new(move |l| o.borrow_mut().push(l.to_string())),
    );
    let parsed = Parser::new(
        &mut st,
        input.as_bytes().to_vec(),
        "t.eo",
        is_signature,
        is_reference,
    )
    .parse_all();
    let result = match parsed {
        Ok(()) => Ok(st.ck.used_sorry_rule()),
        Err(e) => Err(e.to_string()),
    };
    Run {
        result,
        warnings: warnings.take(),
        stdout: stdout.take(),
    }
}

/// Runs the input as a signature (a `.eo` file).
fn run(input: &str) -> Run {
    run_as(input, true, false)
}

const EQ: &str = "(declare-const Int Type)
(declare-parameterized-const = ((T Type :implicit)) (-> T T Bool))
(declare-const a Int)
(declare-const b Int)
";

#[test]
fn accepts_a_small_proof() {
    let r = run(&format!(
        "{EQ}(declare-rule symm ((T Type) (x T) (y T)) :premises ((= x y)) :conclusion (= y x))
(assume p1 (= a b))
(step s1 (= b a) :rule symm :premises (p1))"
    ));
    assert_eq!(r.result, Ok(false));
    assert!(r.warnings.is_empty() && r.stdout.is_empty());
}

#[test]
fn rejects_a_wrong_conclusion() {
    let r = run(&format!(
        "{EQ}(declare-rule symm ((T Type) (x T) (y T)) :premises ((= x y)) :conclusion (= y x))
(assume p1 (= a b))
(step s1 (= b b) :rule symm :premises (p1))"
    ));
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:7.43: Unexpected conclusion for rule symm:\n    Proves: (_ (= b) a)\n  \
         Expected: (_ (= b) b)\n"
    );
}

#[test]
fn explains_a_step_that_does_not_apply() {
    let r = run(&format!(
        "{EQ}(declare-rule refl ((T Type) (x T)) :args (x x) :conclusion (= x x))
(step s1 :rule refl :args (a b))"
    ));
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:6.31: A step of rule refl failed to check.\nExpected args: [x, x]\n\
         Provided args: [a, b]\n\n"
    );
}

#[test]
fn reports_type_errors() {
    let r = run("(declare-const Int Type)\n(declare-const a Int)\n(define x () (a a) :type Int)");
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:3.26: Type checking failed:\nExpression: (a a)\nMessage: Non-function a \
         as head of APPLY\nIts type is Int\n\n"
    );
}

#[test]
fn sorry_rules_make_the_proof_incomplete() {
    let rule = "(declare-rule trust ((F Bool)) :args (F) :conclusion F :sorry)\n";
    assert_eq!(run(rule).result, Ok(false));
    let r = run(&format!("{rule}(step p0 false :rule trust :args (false))"));
    assert_eq!(r.result, Ok(true));
}

#[test]
fn evaluates_programs_and_operators() {
    let r = run("(declare-const Int Type)
(declare-consts <numeral> Int)
(program fact ((n Int))
  :signature (Int) Int
  (((fact 0) 1)
   ((fact n) (eo::mul n (fact (eo::add n -1))))))
(define f5 () (fact 5) :is_eq 120)
(define q () (eo::zdiv -7 2) :is_eq -4)
(define bad () (fact 1 2))");
    assert_eq!(r.result, Ok(false));
    assert_eq!(
        r.warnings,
        ["Wrong number of arguments when applying program fact, 2 arguments expected, got 3"]
    );
}

#[test]
fn desugars_by_attribute() {
    let r = run(
        "(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)
(declare-const a Bool)
(declare-const b Bool)
(define l () (or a b a))
(define t1 () (eo::list_len or l) :is_eq 3)
(define t2 () (eo::list_setof or l) :is_eq (or a b))
(define t3 () (eo::list_rev or l) :is_eq (or b a))",
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:7.49: Terms are not equal:\nExpression: (eo::define ((_v0 (_ or a))) (_ _v0 \
         (_ (_ or b) (_ _v0 false))))\nTarget expression: (_ (_ or b) (_ (_ or a) false))\n\n"
    );
}

#[test]
fn warns_and_goes_on() {
    let r = run("(declare-const Int Type)
(program foo ((x Int :list :list))
  :signature (Int) Int
  (((foo x) x)))
(echo \"hi\")");
    assert_eq!(r.result, Ok(false));
    assert_eq!(
        r.warnings,
        ["Cannot set the constructor kind for a term more than once (list and list)"]
    );
    assert_eq!(r.stdout, ["hi"]);
}

#[test]
fn reference_files_read_smt_lib() {
    // `Type` is not a token outside signatures
    let r = run_as("(declare-const Int Type)", false, true);
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:1.20: Could not find symbol Type\n"
    );
    let r = run_as(
        "(set-logic ALL)\n(declare-fun p () Bool)\n(assert p)\n(check-sat)\n(get-model)",
        false,
        true,
    );
    assert_eq!(r.result, Ok(false));
}

/// A reference file has exactly one query, `check-sat` or
/// `check-sat-assuming` (Ethos #309): none is an error at the end of the
/// file, or at the `exit` that ends it; a second is an error after its
/// assumptions.
#[test]
fn a_reference_file_has_exactly_one_query() {
    let r = run_as(
        "(set-logic ALL)\n(declare-fun p () Bool)\n(assert p)\n(get-model)",
        false,
        true,
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:4.11: Expected check-sat or check-sat-assuming in reference file\n"
    );
    let r = run_as(
        "(declare-const a Bool)\n(assert a)\n(exit)\n(check-sat)\n",
        false,
        true,
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:3.6: Expected check-sat or check-sat-assuming in reference file\n"
    );
    let r = run_as(
        "(declare-const a Bool)\n(assert a)\n(check-sat)\n(reset-assertions)\n\
         (check-sat-assuming (a))\n",
        false,
        true,
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:5.23: Reference files with multiple check-sat or check-sat-assuming \
         commands are not supported\n"
    );
}

/// The commands after the query of a reference file are read, but are not
/// part of it (Ethos #309): a `reset` after it is ignored, so that the
/// symbols stay declared, and so are assertions and `reset-assertions`.
#[test]
fn a_reference_file_ends_its_assertions_at_the_query() {
    let r = run_as(
        "(declare-const a Bool)\n(check-sat)\n(reset)\n(declare-const a Int)\n",
        false,
        true,
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:4.18: Could not find symbol Int\n"
    );
    let r = run_as(
        "(declare-const a Bool)\n(check-sat)\n(reset)\n(declare-const b Bool)\n(assert b)\n\
         (reset-assertions)\n(get-model)\n(exit)\n",
        false,
        true,
    );
    assert_eq!(r.result, Ok(false));

    // Ethos's reference-assert-after-check-sat.smt2, without its define-fun
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("reference-after-query");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("r.smt2"),
        "(declare-const p0 Bool)\n(declare-const p1 Bool)\n(assert p0)\n(check-sat)\n\
         (assert p1)\n(reset-assertions)\n(reset)\n(get-model)\n(exit)\n",
    )
    .unwrap();
    let proof = |assumes: &str| {
        let path = dir.join("t.eo");
        let text = format!(
            "(declare-const p0 Bool)\n(declare-const p1 Bool)\n(reference \"r.smt2\")\n{assumes}"
        );
        std::fs::write(&path, &text).unwrap();
        let mut st = State::new(Options::default(), Box::new(|_| {}), Box::new(|_| {}));
        let name = path.to_str().unwrap().to_string();
        pathos_elab::include_file(&mut st, &name, false, false, None)
            .map_err(|e| e.to_string().replace(&name, "t.eo"))
    };
    assert_eq!(proof("(assume @p0 p0)\n"), Ok(()));
    assert_eq!(
        proof("(assume @p0 p0)\n(assume @p1 p1)\n"),
        Err(
            "Error: t.eo:5.13: The assumption @p1 was not part of the referenced assertions\n"
                .to_string()
        )
    );
}

/// Runs `proof`, named `t.pf`, in a directory of its own with the files
/// `files`, and returns the error, with the path of the file it is in cut
/// to the file's name (the error is in one of `files`).
fn run_in_dir(dir: &str, files: &[(&str, &str)], proof: &str) -> Result<(), String> {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let path = dir.join("t.pf");
    std::fs::write(&path, proof).unwrap();
    let mut st = State::new(Options::default(), Box::new(|_| {}), Box::new(|_| {}));
    let name = path.to_str().unwrap().to_string();
    pathos_elab::include_file(&mut st, &name, false, false, None).map_err(|e| {
        let e = e.to_string();
        match files.iter().find_map(|(f, _)| e.find(&format!("{f}:"))) {
            Some(i) => format!("Error: {}", &e[i..]),
            None => e,
        }
    })
}

/// A signature for the reference files below.
const REFERENCE_SIGNATURE: &str = "(declare-const Int Type)\n(declare-consts <numeral> Int)\n\
    (declare-const String Type)\n(declare-consts <string> String)\n\
    (define @List () eo::List)\n(define @list () eo::List::cons)\n\
    (declare-parameterized-const = ((T Type :implicit)) (-> T T Bool))\n\
    (declare-const forall (-> @List Bool Bool) :binder @list)\n\
    (declare-const f (-> Int Int Bool))\n(declare-const f (-> Int Bool Bool))\n";

/// In a reference file, `((_ f i1 ... in) a1 ... am)` is the application
/// `(f i1 ... in a1 ... am)`, so that an overload of `f` is resolved by
/// all its arguments (Ethos #321): before, `(_ f 1)` took the last
/// overload, and `((_ f 1) 2)` did not type check.
#[test]
fn an_indexed_identifier_is_resolved_by_all_the_arguments() {
    let r = run_in_dir(
        "reference-indexed-overload",
        &[
            ("s.eo", REFERENCE_SIGNATURE),
            (
                "r.smt2",
                "(assert ((_ f 1) true))\n(assert ((_ f 1) 2))\n(check-sat)\n",
            ),
        ],
        "(include \"s.eo\")\n(reference \"r.smt2\")\n(assume @a (f 1 true))\n\
         (assume @b (f 1 2))\n",
    );
    assert_eq!(r, Ok(()));
}

/// With `reference-define-fun` set to `macro`, here by `set-option` (Ethos
/// #322), a `define-fun` in a reference file is a macro, and an expansion
/// that would capture a variable is an error.
#[test]
fn a_reference_macro_does_not_capture() {
    let r = run_in_dir(
        "reference-macro-capture",
        &[
            ("s.eo", REFERENCE_SIGNATURE),
            (
                "r.smt2",
                "(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))\n\
                 (assert (forall ((x Int)) (P x)))\n(check-sat)\n",
            ),
        ],
        "(include \"s.eo\")\n(set-option :reference-define-fun macro)\n(reference \"r.smt2\")\n",
    );
    assert_eq!(
        r,
        Err(
            "Error: r.smt2:2.31: Expanding the definition of P would capture the variable \
             (eo::var \"x\" Int), which is free in the argument for its parameter y and bound \
             in its body. Since definitions are expanded without renaming bound variables, \
             rename the bound variable.\n"
                .to_string()
        )
    );
}

/// A tab, a line feed or a carriage return in a string literal must be
/// written as an escape (Ethos #309), as in cvc5.
#[test]
fn whitespace_other_than_space_is_an_error_in_a_string_literal() {
    let r = run(
        "(declare-const String Type)\n(declare-consts <string> String)\n\
         (define s () \"a\tb\")",
    );
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:3.14: Illegal string character, whitespace other than space must be \
         encoded as an escape sequence, e.g. \\u{9} for tab\n"
    );
    let r = run(
        "(declare-const String Type)\n(declare-consts <string> String)\n\
         (define s () \"a b\\u{9}\")",
    );
    assert_eq!(r.result, Ok(false));
}

/// Every character of a quoted symbol is kept in a bound variable's name,
/// whitespace and bytes from 128 up included (Ethos #309), so names that
/// differ in them are distinct (Ethos's string-whitespace-not-dropped.eo).
#[test]
fn bound_variable_names_keep_every_character() {
    let sig = "(declare-const String Type)
(declare-consts <string> String)
(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const @List Type)
(declare-const @list.nil @List)
(declare-parameterized-const @list ((T Type :implicit)) (-> T @List @List) :right-assoc-nil @list.nil)
(declare-const forall (-> @List Bool Bool) :binder @list)
(declare-const P (-> Int Bool))
(declare-rule check ((b Bool)) :args (b) :requires ((b true)) :conclusion true)
";
    let r = run(&format!(
        "{sig}(define s1 () \"a\\u{{9}}b\")
(step @p0 true :rule check :args ((eo::not (eo::is_eq s1 \"ab\"))))
(step @p1 true :rule check :args ((eo::is_eq (eo::len s1) 3)))
(define F1 () (forall ((|a\tb| Int)) (P |a\tb|)))
(define F2 () (forall ((|ab| Int)) (P |ab|)))
(step @p2 true :rule check :args ((eo::not (eo::is_eq F1 F2))))"
    ));
    assert_eq!(r.result, Ok(false));
    // a name's bytes are its characters, as the reference prints them
    let r = run(&format!(
        "{sig}(step @p3 true :rule check :args ((forall ((|é\n| Int)) (P |é\n|))))"
    ));
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:13.4: A step of rule check failed to check.\nEvaluation failed: (eo::define \
         ((_v0 (eo::var \"\\u{c3}\\u{a9}\\u{a}\" Int))) (eo::requires (_ (_ forall (_ (_ @list \
         _v0) @list.nil)) (P _v0)) true true))\n\n"
    );
}

/// The nil of an overloaded operator whose `:right-assoc-nil` depends on its
/// parameters is computed for the overload being tried (Ethos #307,
/// overload-param-nil.eo): not for the operator first resolved, here a
/// constant of type `Type`.
#[test]
fn overloads_compute_their_own_parameterized_nil() {
    let r = run(
        "(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const BitVec (-> Int Type))
(declare-consts <binary> (BitVec (eo::len eo::self)))
(declare-parameterized-const bvor ((m Int :implicit)) (-> (BitVec m) (BitVec m) (BitVec m)) :right-assoc-nil (eo::to_bin m 0))
(declare-const bvor Type)
(define y () (bvor #b01))
(declare-const z (eo::requires (eo::typeof y) (BitVec 2) Bool))",
    );
    assert_eq!(r.result, Ok(false));
}

/// The premises of a `:premise-list` rule are a list also if there is one,
/// and the operator is marked `:right-assoc-non-singleton-nil` (Ethos #328,
/// premise-list-non-singleton.eo): one premise `a` is `(_ and a true)`, so
/// a premise `(and a b)` is not taken to be the two premises `a` and `b`.
#[test]
fn a_premise_list_of_one_premise_is_not_collapsed() {
    let sig = "(declare-const and (-> Bool Bool Bool) :right-assoc-non-singleton-nil true)
(declare-rule and-intro ((F Bool)) :premise-list F and :conclusion F)
(declare-rule first ((F Bool) (Fs Bool :list)) :premise-list (_ and F Fs) and :conclusion F)
(declare-const a Bool)
(declare-const b Bool)
(assume p0 a)
(assume p2 (and a b))
(step s0 true :rule and-intro :premises ())
(step s1 (_ and a true) :rule and-intro :premises (p0))
(step s2 (_ and (and a b) true) :rule and-intro :premises (p2))
(step s3 (and a b) :rule first :premises (p2))
";
    assert_eq!(run(sig).result, Ok(false));
    let r = run(&format!("{sig}(step s4 a :rule and-intro :premises (p0))"));
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:12.42: Unexpected conclusion for rule and-intro:\n    Proves: (_ (_ and a) \
         true)\n  Expected: a\n"
    );
}

/// The lists built for `:arg-list`, `:binder` and `:let-binder`
/// applications are not collapsed either (Ethos #328,
/// arg-list-non-singleton.eo and binder-non-singleton.eo); what the user
/// writes is: `(and a)` is `a`.
#[test]
fn argument_and_binder_lists_of_one_element_are_not_collapsed() {
    let sig = "(declare-const and (-> Bool Bool Bool) :right-assoc-non-singleton-nil true)
(declare-const f (-> Bool Bool) :arg-list and)
(declare-const a Bool)
(declare-const b Bool)
(declare-const Int Type)
(declare-const @List Type)
(declare-const @nil @List)
(declare-parameterized-const @cons ((T Type :implicit)) (-> T @List @List) :right-assoc-non-singleton-nil @nil)
(declare-parameterized-const @pair ((U Type :implicit) (T Type :implicit)) (-> U T @List))
(declare-const forall (-> @List Bool Bool) :binder @cons)
(declare-const let (-> @List Bool Bool) :let-binder (@pair @cons))
(declare-const P (-> Int Bool))
(define t1 () (f a) :is_eq (_ f (_ and a true)))
(define t2 () (f a b) :is_eq (_ f (and a b)))
(define t3 () (forall ((x Int)) (P x)) :is_eq (forall (_ @cons (eo::var \"x\" Int) @nil) (P (eo::var \"x\" Int))))
(define t4 () (let ((y a)) y) :is_eq (let (_ @cons (@pair (eo::var \"y\" Bool) a) @nil) (eo::var \"y\" Bool)))
(define t5 () (and a) :is_eq a)
";
    assert_eq!(run(sig).result, Ok(false));
    let r = run(&format!("{sig}(define t6 () (f a) :is_eq (_ f a))"));
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:18.34: Terms are not equal:\nExpression: (_ f (_ (_ and a) true))\nTarget \
         expression: (_ f a)\n\n"
    );
}

/// The operator of a `:premise-list` may be overloaded after the rule is
/// declared: the premises are still built with it (Ethos #328,
/// premise-list-overload-after.eo).
#[test]
fn a_premise_list_operator_may_be_overloaded_afterwards() {
    let r = run("(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const and (-> Bool Bool Bool) :right-assoc-non-singleton-nil true)
(declare-rule r ((F Bool)) :premise-list F and :conclusion F)
(declare-const a Bool)
(define a-list () (_ and a true))
(declare-const and (-> Int Int Int) :right-assoc-nil 0)
(assume p0 a)
(step s0 true :rule r :premises ())
(step s1 a-list :rule r :premises (p0))");
    assert_eq!(r.result, Ok(false));
}

/// The operator of a `:premise-list` must have a ground nil terminator and
/// take formulas as its elements (Ethos #328): `:right-assoc` operators
/// and nils with parameters are refused where the rule is declared.
#[test]
fn a_premise_list_operator_needs_a_ground_nil_and_formulas() {
    let cases = [
        (
            "(declare-const and (-> Bool Bool Bool) :right-assoc)
(declare-rule r ((F Bool)) :premise-list F and :conclusion F)",
            "Error: t.eo:2.44: Expected an n-ary operator with a ground nil terminator for \
             :premise-list, got and\n",
        ),
        (
            "(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const plus (-> Int Int Int) :right-assoc-nil 0)
(declare-rule r ((F Int)) :premise-list F plus :conclusion true)",
            "Error: t.eo:4.43: Expected an operator that takes formulas as its elements for \
             :premise-list, got plus\n",
        ),
        (
            "(declare-const List (-> Type Type))
(declare-parameterized-const nil ((T Type)) (List T))
(declare-parameterized-const cons ((T Type :implicit)) (-> T (List T) (List T)) :right-assoc-nil (nil T))
(declare-rule r ((F (List Bool))) :premise-list F cons :conclusion true)",
            "Error: t.eo:4.51: Expected an n-ary operator with a ground nil terminator for \
             :premise-list, got cons\n",
        ),
    ];
    for (input, err) in cases {
        assert_eq!(run(input).result.unwrap_err(), err, "{input}");
    }
}

/// The operators given to `:premise-list`, `:chainable`, `:pairwise`,
/// `:arg-list`, `:binder` and `:let-binder` must be symbols that are not
/// overloaded where they are given (Ethos #328), the overload declared
/// first included, so `eo::as` and `as` cannot choose one.
#[test]
fn list_operators_must_be_symbols_that_are_not_overloaded() {
    let cases = [
        (
            "(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const and (-> Bool Bool Bool) :right-assoc-nil true)
(declare-const and (-> Int Int Int) :right-assoc-nil 0)
(declare-rule r ((F Bool)) :premise-list F (eo::as and (-> Bool Bool Bool)) :conclusion F)",
            "Error: t.eo:5.75: Expected a symbol that is not overloaded for :premise-list, got \
             and\n",
        ),
        (
            "(declare-const and (-> Bool Bool Bool) :right-assoc-nil true)
(declare-const and (-> Bool Bool) )
(declare-parameterized-const = ((T Type :implicit)) (-> T T Bool) :chainable and)",
            "Error: t.eo:3.78: Expected a symbol that is not overloaded for :chainable, got and\n",
        ),
        (
            "(declare-const Int Type)
(declare-const @List Type)
(declare-const @nil @List)
(declare-const @pair (-> Int Int Int))
(declare-const @cons (-> Int @List @List) :right-assoc-nil @nil)
(declare-const @cons (-> Bool @List @List) :right-assoc-nil @nil)
(declare-const let (-> @List Bool Bool) :let-binder (@pair @cons))",
            "Error: t.eo:7.65: Expected a symbol that is not overloaded for :let-binder, got \
             @cons\n",
        ),
        (
            "(declare-const Int Type)
(declare-const @List Type)
(declare-const @nil @List)
(declare-const @cons (-> Int @List @List) :right-assoc-nil @nil)
(declare-const @cons (-> Bool @List @List) :right-assoc-nil @nil)
(declare-const forall (-> @List Bool Bool) :binder (as @cons @List))",
            "Error: t.eo:6.67: Expected a symbol that is not overloaded for :binder, got (as @cons \
             @List)\n",
        ),
    ];
    for (input, err) in cases {
        assert_eq!(run(input).result.unwrap_err(), err, "{input}");
    }
}

/// `define` cannot bind a name that is already bound (Ethos #328,
/// overload-define-fail.eo): a second name for an operator could change how
/// the operator itself is parsed.
#[test]
fn define_cannot_overload_a_name() {
    let r = run("(declare-const Int Type)
(declare-const f (-> Int Int))
(define f () Int)");
    assert_eq!(
        r.result.unwrap_err(),
        "Error: t.eo:3.9: Cannot define f, since the symbol is already bound\n"
    );
}

/// The proof of a step whose name is reused is marked as overloaded; once
/// no name is bound to it, at the end of its scope, a proof of the same
/// formula is not (Ethos #328, which erases the attributes of the terms it
/// deletes; overload-reuse-step-name.eo). While another name is bound to
/// it, it stays marked, as in Ethos.
#[test]
fn a_reused_step_name_does_not_outlive_its_scope() {
    let sig = "(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)
(declare-const => (-> Bool Bool Bool) :right-assoc)
(declare-const a Bool)
(declare-const b Bool)
(declare-rule or-intro ((F Bool) (G Bool)) :premises (F) :args (G) :conclusion (or F G))
(declare-rule scope ((F Bool) (G Bool)) :assumption F :premises (G) :conclusion (=> F G))
(assume q a)
";
    let scope = "(assume-push @a a)
(step @p (or a a) :rule or-intro :premises (@a) :args (a))
(step @p (or a b) :rule or-intro :premises (@a) :args (b))
(step-pop @r (=> a a) :rule scope :premises (@a))
";
    let step = "(step @s (or a b) :rule or-intro :premises (q) :args (b))\n";
    let r = run(&format!("{sig}{scope}{step}(define x () (@s a))"));
    assert_eq!(r.result, Ok(false));
    assert!(r.warnings.is_empty(), "{:?}", r.warnings);
    let r = run(&format!("{sig}{step}{scope}(define x () (@s a))"));
    assert_eq!(r.result, Ok(false));
    assert_eq!(
        r.warnings,
        [
            "No overload found when constructing application [(eo::pf (_ (_ or a) (_ (_ or b) \
          false))), a]"
        ]
    );
}

#[test]
fn deep_terms_do_not_overflow_the_stack() {
    // 200,000 nested applications: parsed, typed and printed iteratively.
    let depth = 200_000;
    let mut input = String::from(
        "(declare-const Int Type)\n(declare-const f (-> Int Int))\n(declare-const a Int)\n\
         (define x () ",
    );
    for _ in 0..depth {
        input.push_str("(f ");
    }
    input.push('a');
    for _ in 0..depth {
        input.push(')');
    }
    input.push_str(" :type Bool)");
    let err = run(&input).result.unwrap_err();
    assert!(err.starts_with("Error: t.eo:4."), "{}", &err[..60]);
    assert!(err.contains("Expression of unexpected type:"));
    assert!(err.ends_with("      Type: Int\n  Expected: Bool\n\n"));
}

// The tests below come from the first fuzzing run (docs/history/reviews/fuzz-1.md).

#[test]
fn eo_var_takes_two_arguments() {
    let r = run("(declare-const Int Type)
(define y () (eo::var Int) :type Int)");
    assert_eq!(
        r.result,
        Err("Error: t.eo:2.26: Expected two arguments to eo::var\n".to_string())
    );
    let r = run("(define a () (eo::nameof (eo::var)))");
    assert_eq!(
        r.result,
        Err("Error: t.eo:1.34: Expected two arguments to eo::var\n".to_string())
    );
}

/// An operator applied to the wrong number of arguments is not evaluated:
/// each attempt warns, and the application stays as it is.
#[test]
fn an_operator_with_the_wrong_number_of_arguments_is_stuck() {
    let r = run("(declare-const Int Type)
(declare-consts <numeral> Int)
(program f ((x Int)) :signature (Int) Int (((f x) (eo::ite (eo::is_eq x) 1 2))))
(define y () (f 4))
(define z () (eo::requires (f 4) 1 Int))
(declare-const w z)");
    assert_eq!(
        r.result,
        Err("Error: t.eo:6.18: Type checking failed:
Expression: (eo::requires (eo::ite (eo::is_eq 4) 1 2) 1 Int)
Message: Incorrect arity for EVAL_IS_EQ

"
        .to_string())
    );
    assert_eq!(
        r.warnings,
        [
            "Wrong number of arguments when applying literal op EVAL_IS_EQ, 1 arguments",
            "Wrong number of arguments when applying literal op EVAL_IS_EQ, 1 arguments ([4])",
            "Wrong number of arguments when applying literal op EVAL_IS_EQ, 1 arguments ([4])",
        ]
    );
}

/// A NUL character, like any control character other than whitespace, is
/// an error in a quoted symbol and in a string literal.
#[test]
fn a_nul_character_in_a_quoted_token_is_an_error() {
    let r = run("(declare-const a Type)
(declare-const |ab\0cd| Type)
(define x () a :type |a|)");
    assert_eq!(
        r.result,
        Err("Error: t.eo:2.16: Illegal character in quoted symbol\n".to_string())
    );
    let r = run("(declare-const |\0| Type)");
    assert_eq!(
        r.result,
        Err("Error: t.eo:1.16: Illegal character in quoted symbol\n".to_string())
    );
    let r = run("(declare-const a Bool)\n(define b () |ab\0cd)\n");
    assert_eq!(
        r.result,
        Err("Error: t.eo:2.14: Illegal character in quoted symbol\n".to_string())
    );
    let control = "Control characters other than whitespace are not permitted in string \
                   literals, they must be encoded as escape sequences\n";
    let r = run("(echo \"\0\")");
    assert_eq!(r.result, Err(format!("Error: t.eo:1.7: {control}")));
    let r = run("(declare-const a Bool)\n(define b () \"ab\0cd)\n");
    assert_eq!(r.result, Err(format!("Error: t.eo:2.14: {control}")));
}

/// The constructors of a `:let-binder` (and of a `:binder`) may not depend
/// on the operator's parameters.
#[test]
fn a_let_binder_constructor_may_not_depend_on_parameters() {
    let r = run("(declare-const @List Type)
(declare-const @nil @List)
(declare-parameterized-const @cons () (-> @List) :right-assoc-nil @nil)
(declare-parameterized-const @pair ((U Type :implicit) (T Type :implicit)) (-> U T ))
(declare-parameterized-const myLet ((T Type :implicit)) (-> @List T @pair) :let-binder (T @cons))
(assume @p0 (myLet ((y true)) y))");
    assert_eq!(
        r.result,
        Err(
            "Error: t.eo:5.97: The constructors given by :let-binder cannot depend on \
             parameters\n"
                .to_string()
        )
    );
}

/// Ethos counts the bits to extract in 32 bits: bits 0 to 2^32 - 1 of a
/// bit-vector of that width are no bits at all.
#[test]
fn extracting_two_to_the_32_bits_gives_the_empty_bit_vector() {
    let r = run(
        "(define a () (eo::extract (eo::to_bin 4294967295 0) 0 4294967295))
(define b () (eo::len a))",
    );
    assert_eq!(r.result, Ok(false));
}

/// `eo::concat` of binaries whose widths add up past 2^32 - 1 ends the run
/// (`cvc5/ethos#297`), with the message alone, as Ethos's `EO_FATAL`.
#[test]
fn concatenating_past_two_to_the_32_bits_is_fatal() {
    let r = run(
        "(declare-const a (eo::requires (eo::len (eo::concat (eo::to_bin 4294967295 0) \
         (eo::to_bin 1 0))) 0 Bool))",
    );
    assert_eq!(
        r.result,
        Err(
            "eo::concat of binaries whose widths add up to 4294967296, more than 4294967295"
                .to_string()
        )
    );
}

/// A width of 2^32 - 1 is still a width.
#[test]
fn concatenating_up_to_two_to_the_32_minus_one_bits_evaluates() {
    let r = run(
        "(declare-const a (eo::requires (eo::len (eo::concat (eo::to_bin 4294967294 0) \
         (eo::to_bin 1 0))) 4294967295 Bool))",
    );
    assert_eq!(r.result, Ok(false));
}

/// Ethos stops at the fatal error: the warning that building the rest of
/// the term gives, and the command's own outcome, do not happen.
#[test]
fn nothing_after_a_fatal_error_counts() {
    let r = run(
        "(define a () (eo::not (eo::concat (eo::to_bin 4294967295 0) (eo::to_bin 2 0)) true))
(define b () (eo::not true false))",
    );
    assert_eq!(
        r.result,
        Err(
            "eo::concat of binaries whose widths add up to 4294967297, more than 4294967295"
                .to_string()
        )
    );
    assert!(r.warnings.is_empty(), "{:?}", r.warnings);
}

/// The fatal error of an `eo::concat` reached through a program's body and
/// an `eo::requires` (its arguments known only once the program is
/// applied), and of one in a branch an `eo::ite` drops: Ethos evaluates
/// both and stops there.
#[test]
fn a_fatal_error_in_a_program_or_a_dropped_branch() {
    let msg = "eo::concat of binaries whose widths add up to 4294967296, more than 4294967295";
    let r = run("(program p ((x Bool)) :signature (Bool) Bool
  (((p x) (eo::requires (eo::len (eo::concat (eo::to_bin 4294967295 x) (eo::to_bin 1 0))) 0 x))))
(define d () (p 0))");
    assert_eq!(r.result, Err(msg.to_string()));
    let r = run(
        "(define d () (eo::ite false (eo::concat (eo::to_bin 4294967295 0) (eo::to_bin 1 0)) true))",
    );
    assert_eq!(r.result, Err(msg.to_string()));
}

/// The first fatal error is the one reported.
#[test]
fn the_first_fatal_error_wins() {
    let r = run(
        "(define d () (eo::concat (eo::concat (eo::to_bin 4294967295 0) (eo::to_bin 1 0)) \
         (eo::concat (eo::to_bin 4294967295 0) (eo::to_bin 2 0))))",
    );
    assert_eq!(
        r.result,
        Err(
            "eo::concat of binaries whose widths add up to 4294967296, more than 4294967295"
                .to_string()
        )
    );
}

const AS_DECLS: &str = "(declare-const Int Type)
(declare-consts <numeral> Int)
";

/// `(as c T)` and `((as f T) t)` on a symbol that is not ambiguous are `c`
/// and `(f t)` when those have type `T` (`cvc5/ethos#278`); among overloads
/// of that type, the most recently declared.
#[test]
fn as_on_a_symbol_that_is_not_ambiguous_takes_the_latest_overload() {
    let order = |req: &str| {
        format!(
            "{AS_DECLS}(declare-const c Int)
(define c1 () c)
(declare-const f (-> Int Int))
(define f1 () f)
(declare-const c Int)
(declare-const f (-> Int Int))
(declare-rule r ((a Int) (b Int)) :args (a b) :requires (((eo::is_eq a b) {req})) :conclusion true)
(step s1 true :rule r :args ((as c Int) c1))
(step s2 true :rule r :args (((as f Int) 1) (f1 1)))"
        )
    };
    assert_eq!(run(&order("false")).result, Ok(false));
    assert_eq!(
        run(&order("true")).result,
        Err("Error: t.eo:10.43: A step of rule r failed to check.\n\
             Evaluation failed: (eo::requires false true true)\n\n"
            .to_string())
    );
    // of the overloads, the one whose application has the type
    let r = run(&format!(
        "{AS_DECLS}(declare-const f (-> Int Int))
(declare-const f (-> Int Bool))
(define x () ((as f Int) 1) :type Int)
(define y () ((as f Bool) 1) :type Bool)"
    ));
    assert_eq!(r.result, Ok(false));
}

/// Where no overload has the type, the bogus `as` term is built, which does
/// not type check: the symbol is not tried as if it had one declaration.
#[test]
fn as_with_a_type_no_overload_has_does_not_type_check() {
    let r = run(&format!(
        "{AS_DECLS}(declare-const f (-> Int Int))
(declare-const f (-> Int Bool))
(define x () ((as f Int) 1 2) :type Int)"
    ));
    assert_eq!(
        r.result,
        Err("Error: t.eo:5.37: Type checking failed:\n\
             Expression: (_ (_ (as f Int) 1) 2)\n\
             Message: Encountered bad type for as\n\n"
            .to_string())
    );
}

/// `as` on a symbol that is not ambiguous needs a ground type where the
/// term stays an `as` term, inside an application; where it resolves to
/// the symbol at once, nothing is checked.
#[test]
fn as_on_a_symbol_that_is_not_ambiguous_needs_a_ground_type() {
    let r = run(&format!(
        "{AS_DECLS}(declare-const f (-> Int Int))
(program mk ((T Type) (x Int))
  :signature (Type Int) T
  (((mk T x) ((as f T) x))))"
    ));
    assert_eq!(
        r.result,
        Err(
            "Error: t.eo:6.22: Expected a ground type for as on a symbol that is not \
             ambiguous\n"
                .to_string()
        )
    );
    let r = run("(program p ((T Type) (x T))
  :signature (T) T
  (((p x) (as x T))))");
    assert_eq!(r.result, Ok(false));
}

/// The datatypes of one `declare-datatypes` have distinct names (Ethos
/// #301); the error is at the repeated one's arity, whatever the arities.
#[test]
fn declare_datatypes_rejects_a_name_declared_twice() {
    let r = run("(declare-datatypes ((D 0) (E 0) (D 1)) (((a)) ((b)) ((c))))");
    assert_eq!(
        r.result,
        Err(
            "Error: t.eo:1.36: Datatype D is declared more than once in the same \
             declare-datatypes\n"
                .to_string()
        )
    );
    let r = run("(declare-datatypes ((D 0) (E 0)) (((a)) ((b))))");
    assert_eq!(r.result, Ok(false));
}

/// The value of an option is optional.
#[test]
fn an_option_without_a_value() {
    let r = run("(set-option :x )(");
    assert_eq!(
        r.result,
        Err("Error: t.eo:1.17: Expected Eunoia command\n".to_string())
    );
    assert_eq!(r.warnings, ["Unsupported option or value for option x"]);
}

/// The number of arguments is checked before the list is looked at.
#[test]
fn the_arity_of_a_list_operator_is_checked_first() {
    let r = run(
        "(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)
(declare-const a Bool)
(declare-const and (-> Bool Bool Bool))
(program f ((x Bool)) :signature (Bool) Bool (((f x) (eo::list_find or x))))
(declare-rule r ((x Bool)) :args (x) :conclusion (f x))
(step p :rule r :args ((and a a)))",
    );
    assert_eq!(
        r.result,
        Err("Error: t.eo:6.33: A step of rule r failed to check.
Evaluation failed: (eo::list_find or (_ (and a) a))

"
        .to_string())
    );
    assert_eq!(
        r.warnings,
        [
            "Wrong number of arguments when applying literal op EVAL_LIST_FIND, 2 arguments",
            "Wrong number of arguments when applying literal op EVAL_LIST_FIND, 2 arguments \
             ([or (_ (and a) a)])",
            "Wrong number of arguments when applying literal op EVAL_LIST_FIND, 2 arguments \
             ([or (_ (and a) a)])",
        ]
    );
}

/// Outside a quoted token, a NUL character is no token at all.
#[test]
fn a_nul_character_ends_a_token() {
    let r = run("(declare-const a Bool)\n(define b () :ab\0cd)\n");
    assert_eq!(
        r.result,
        Err("Error: t.eo:2.14: Expected SMT-LIBv2 term, got `:ab` (KEYWORD).\n\n".to_string())
    );
    let r = run("(declare-const a Bool)\n(define b () a\0x)\n");
    assert_eq!(
        r.result,
        Err("Error: t.eo:2.15: Error finding token\n".to_string())
    );
}

/// The operator's type has one argument where two are expected. Ethos finds
/// the element type in it all the same.
#[test]
fn the_nil_terminator_is_found_through_a_malformed_operator_type() {
    let r = run("(declare-parameterized-const L ((T Type)) Type)
(declare-parameterized-const L.nil ((T Type)) (L T))
(declare-parameterized-const L.cons ((T Type :implicit)) (-> T (L T)) :right-assoc-nil (L.nil T))
(declare-const b Bool)
(declare-const c Bool)
(define t () (eo::list_concat L.cons) :is_eq (L.cons b c))");
    assert_eq!(
        r.result,
        Err("Error: t.eo:6.57: Terms are not equal:
Expression: (eo::list_concat L.cons)
Target expression: (_ (_ L.cons b) (_ (_ L.cons c) (L.nil Bool)))

"
        .to_string())
    );
}

#[test]
fn a_chain_without_a_constructor_term_holds_the_null_expression() {
    let decl = "(declare-parameterized-const = ((T Type)) (-> Bool Bool Bool) :chainable T)
(declare-const d Bool)
(declare-const e Bool)
(declare-const f Bool)
";
    let r = run(&format!("{decl}(assume a1 (= d))"));
    assert_eq!(
        r.result,
        Err("Error: t.eo:5.16: Type checking failed:
Expression: ([NONE])
Message: Unknown kind NONE

"
        .to_string())
    );
    assert_eq!(
        r.warnings,
        ["Unknown category for parameterized operator ="]
    );
    let r = run(&format!("{decl}(assume a1 (= d e f))"));
    assert_eq!(
        r.result,
        Err("Error: t.eo:5.20: Type checking failed:
Expression: (_ ([NONE] (_ (_ = d) e)) (_ (_ = e) f))
Message: Checking application of =
Unexpected type of child #1
  Term: e
  Has type: Bool
  Expected type: Type
  Context []


"
        .to_string())
    );
}

/// `(s c b)` has too few arguments and is met three times in one
/// evaluation. Ethos remembers that it failed, so it warns once.
#[test]
fn a_failed_program_application_is_tried_once_per_evaluation() {
    let r = run(
        "(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)
(program s ((x Bool) (y Bool) (l Bool :list) (z Bool)) :signature (Bool Bool Bool) Bool
  (((s x y (or z l)) (_ or (s x y) (s x y l)))))
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(declare-const t (eo::requires (s c b (or a b c)) true Bool))",
    );
    assert_eq!(
        r.warnings,
        [
            "*** Bad number of arguments provided in function call to (s x y (_ (_ or z) l))",
            "  Arguments: [s c b]",
        ]
    );
    assert!(r.result.is_err());
}

/// The statistics for the input under the given `--stats` options, with
/// the numbers that are pathos's own (times, term-store counters) masked
/// and the rows in name order, as the harness compares them.
fn stats(input: &str, options: &[&str]) -> Vec<String> {
    let mut opts = Options::default();
    for o in options {
        assert!(opts.set_option(o, true));
    }
    let mut st = State::new(opts, Box::new(|_| ()), Box::new(|_| ()));
    Parser::new(&mut st, input.as_bytes().to_vec(), "t.eo", true, false)
        .parse_all()
        .unwrap();
    let text = st.ck.stats_string();
    let mut lines: Vec<String> = Vec::new();
    for line in text.lines() {
        let masked = match line.split_once(" = ") {
            Some((name, value)) if !value.starts_with('{') => {
                let unit = if value.ends_with("us") { "us" } else { "" };
                format!("{name} = N{unit}")
            }
            Some((name @ ("checkTime" | "mkExpr"), _)) => format!("{name} = {{}}"),
            _ => match line.split_once(": ") {
                // a rule's row: keep the name and the count
                Some((name, rest)) if rest.contains('%') => {
                    let count = rest.split(' ').next().unwrap();
                    format!("{name}: {count} ...")
                }
                _ => line.to_string(),
            },
        };
        lines.push(masked);
    }
    // The rules come in the order of the time they took: put them in name
    // order instead.
    if let Some(first) = lines
        .iter()
        .position(|l| l.ends_with(" ...") && l.contains(": "))
    {
        let n = lines[first..]
            .iter()
            .take_while(|l| l.ends_with(" ..."))
            .count();
        lines[first..first + n]
            .sort_by(|a, b| a.trim_start_matches(' ').cmp(b.trim_start_matches(' ')));
    }
    for line in &mut lines {
        if let Some(items) = line.strip_prefix("ruleCount = { ") {
            let mut items: Vec<&str> = items.trim_end_matches(" }").split(", ").collect();
            items.sort();
            *line = format!("ruleCount = {{ {} }}", items.join(", "));
        }
    }
    lines
}

const STATS_INPUT: &str = "(declare-const Int Type)
(declare-parameterized-const = ((T Type :implicit)) (-> T T Bool))
(declare-const a Int)
(declare-const b Int)
(program $flip ((T Type) (x T) (y T)) :signature (Bool) Bool
  ((($flip (= x y)) (= y x))))
(declare-rule symm ((F Bool)) :premises (F) :conclusion ($flip F))
(declare-rule |odd name| ((F Bool)) :args (F) :conclusion ($flip F))
(assume p (= a b))
(step q (= b a) :rule symm :premises (p))
(step r (= a b) :rule symm :premises (q))
(step t (= b a) :rule |odd name| :args ((= a b)))
";

#[test]
fn stats_list_the_rules_used() {
    let rule = "=".repeat(84);
    assert_eq!(
        stats(STATS_INPUT, &["stats"]),
        [
            rule.as_str(),
            "mkExprCount = N",
            "newExprCount = N",
            "deleteExprCount = N",
            "symCount = N",
            "litCount = N",
            "time = Nus",
            rule.as_str(),
            "                                  Rule  #      t(us)            t/#(us)   #mkExpr   ",
            rule.as_str(),
            "                                  symm: 2 ...",
            "                            |odd name|: 1 ...",
        ]
    );
}

#[test]
fn stats_all_lists_the_programs_with_the_generated_ones() {
    let rule = "=".repeat(84);
    let lines = stats(STATS_INPUT, &["stats-all"]);
    assert_eq!(
        lines[12..],
        [
            rule.as_str(),
            "                               Program  #      ",
            rule.as_str(),
            "                                 $flip: 3",
            "                         $eo_prog_symm: 2",
            "                   |$eo_prog_odd name|: 1",
        ]
    );
}

#[test]
fn stats_compact_prints_one_line_per_table() {
    let lines = stats(STATS_INPUT, &["stats-all", "stats-compact"]);
    assert_eq!(
        lines[6..],
        [
            "ruleCount = { symm: 2, |odd name|: 1 }",
            "checkTime = {}",
            "mkExpr = {}",
            "progCount = { $flip: 3, $eo_prog_symm: 2, |$eo_prog_odd name|: 1 }",
        ]
    );
    // without steps there is no rule table
    let lines = stats("(declare-const Int Type)\n", &["stats-compact"]);
    assert_eq!(lines.len(), 6);
}
