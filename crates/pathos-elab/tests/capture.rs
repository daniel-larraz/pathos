//! `Options::refuse_capture`, which `pathos` reads with: a `let` value or a
//! macro argument that a binder would capture is refused, as in logos
//! (cvc5/logos#552); anything else is read as Ethos reads it. Without the
//! option, as in `pathos-eo`, every input here is read as Ethos reads it.

use pathos_check::Options;
use pathos_elab::{Parser, State};
use pathos_term::Term;

const CPC: &[u8] = include_bytes!("../../../generated/cpc-checker/Cpc.cached.eo");

const PRELUDE: &str = "(declare-const P (-> Int Bool))
(declare-const Q (-> Int Int Bool))
";

/// Reads `input` after CPC and [`PRELUDE`], and gives the term `t` is
/// defined as, or the error.
fn read(opts: Options, input: &str) -> Result<(State, Term), String> {
    read_after(opts, "", input)
}

/// [`read`], with `sig` read as a signature after CPC.
fn read_after(opts: Options, sig: &str, input: &str) -> Result<(State, Term), String> {
    let mut st = State::new(opts, Box::new(|_| {}), Box::new(|_| {}));
    Parser::new(&mut st, CPC.to_vec(), "Cpc.eo", true, false)
        .parse_all()
        .map_err(|e| e.to_string())?;
    Parser::new(&mut st, sig.as_bytes().to_vec(), "s.eo", true, false)
        .parse_all()
        .map_err(|e| e.to_string())?;
    let proof = format!("{PRELUDE}{input}");
    Parser::new(&mut st, proof.into_bytes(), "t.cpc", false, false)
        .parse_all()
        .map_err(|e| e.to_string())?;
    let t = st.get_var("t").ok_or("t is not defined")?;
    Ok((st, t))
}

/// `t` as `pathos` reads it, shown.
fn cpc(input: &str) -> Result<String, String> {
    let (st, t) = read(Options::cpc_checker(), input)?;
    Ok(st.ck.show(t))
}

/// `t` as Ethos (and `pathos-eo`) reads it, shown.
fn ethos(input: &str) -> String {
    let (st, t) = read(Options::default(), input).unwrap();
    st.ck.show(t)
}

/// `pathos` refuses the input, with the message of a capture, while Ethos
/// reads it.
#[track_caller]
fn refused(input: &str) {
    let e = cpc(input).unwrap_err();
    assert!(e.contains("would be captured"), "{e}");
    ethos(input);
}

/// `pathos` reads the input as Ethos does.
#[track_caller]
fn accepted(input: &str) {
    assert_eq!(cpc(input), Ok(ethos(input)), "{input}");
}

#[test]
fn a_let_value_used_under_a_binder_of_its_variable_is_refused() {
    refused("(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y)))))");
    refused("(define t () (exists ((x Int)) (let ((y x)) (exists ((x Int)) (not (= y x))))))");
    // the inner binder binds other variables too
    refused("(define t () (forall ((x Int)) (let ((y x)) (forall ((z Int) (x Int)) (Q z y)))))");
    let e = cpc("(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y)))))")
        .unwrap_err();
    assert_eq!(
        e,
        "Error: t.cpc:3.68: Cannot substitute y here: it stands for a term mentioning the \
         bound variable x, which a binder between its definition and this use rebinds, so x \
         would be captured\n"
    );
}

#[test]
fn capture_through_a_chain_of_lets_is_refused() {
    refused(
        "(define t () (forall ((x Int)) (let ((y x)) (let ((z y)) (forall ((x Int)) (P z))))))",
    );
    // the inner let is under the inner binder: z is bound after it, and
    // its value y is the captured one
    refused(
        "(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (let ((z x)) \
         (forall ((x Int)) (= x z)))))))",
    );
    refused("(define t () (forall ((x Int)) (let ((y (+ x 1))) (forall ((x Int)) (P y)))))");
}

#[test]
fn a_variable_free_outside_its_own_binder_in_a_value_is_carried() {
    refused(
        "(define t () (forall ((x Int)) (let ((y (and (P x) (forall ((x Int)) (P x))))) \
         (forall ((x Int)) y))))",
    );
}

#[test]
fn a_binder_of_the_same_name_and_another_type_is_refused_too() {
    refused("(define t () (forall ((x Int)) (let ((y x)) (forall ((x Bool)) (and x (P y))))))");
}

#[test]
fn a_let_without_capture_is_read_as_ethos_reads_it() {
    // y is never used under the inner binder (a dead let)
    accepted(
        "(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x (@var \"x\" Int))))))",
    );
    assert_eq!(
        cpc(
            "(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x (@var \"x\" Int))))))"
        ),
        cpc("(define t () (forall ((x Int)) (forall ((x Int)) (= x x))))"),
    );
    // used only outside the inner binder
    accepted("(define t () (forall ((x Int)) (let ((y x)) (and (P y) (forall ((x Int)) (P x))))))");
    // the inner binder binds another name
    accepted("(define t () (forall ((x Int)) (let ((y x)) (forall ((z Int)) (Q y z)))))");
    // values mentioning no bound variable, or only their own
    accepted("(define t () (forall ((x Int)) (let ((y 1)) (forall ((x Int)) (Q y x)))))");
    accepted("(define t () (let ((y (forall ((x Int)) (P x)))) (forall ((x Int)) (and y (P x)))))");
    // a let outside every binder, as cvc5 writes them
    accepted("(define t () (let ((y 1)) (forall ((x Int)) (Q y x))))");
    // a let under the binder it uses, and used there
    accepted("(define t () (forall ((x Int)) (let ((y (+ x 1))) (P y))))");
    // a binder variable used under a binder of another variable
    accepted("(define t () (forall ((x Int)) (forall ((z Int)) (Q x z))))");
    // nested binders of one name, as cvc5 writes them
    accepted(
        "(define t () (forall ((x Int)) (and (P x) (forall ((x Int)) (P x)) (exists ((x Int)) \
         (P x)))))",
    );
}

/// A shadowed `let` name may still be chosen by overloading, at the head of
/// an application or in `as`: there it counts too.
#[test]
fn a_shadowed_let_name_counts_where_overloading_may_choose_it() {
    // the inner y is the one meant: no overloading
    accepted(
        "(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (let ((y 1)) (P y))))))",
    );
    // (as y Int) may choose either y
    refused(
        "(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (let ((y true)) \
         (P (as y Int)))))))",
    );
}

/// A variable list given as a term, `(@list ...)`, binds no name, as in
/// logos (`parseBinderApp` reads only a sorted variable list): the terms
/// in it are read as written, and `(@var "x" Int)` is the variable it
/// names, wherever it occurs.
#[test]
fn a_variable_list_given_as_a_term_binds_no_name() {
    accepted(
        "(define t () (forall ((x Int)) (let ((v (@var \"x\" Int))) (forall (@list v) (P v)))))",
    );
    accepted(
        "(define t () (forall ((x Int)) (let ((y x)) (forall (@list (@var \"x\" Int)) (Q y x)))))",
    );
}

#[test]
fn a_macro_argument_a_binder_of_its_body_captures_is_refused() {
    let f = "(define f ((y Int)) (forall ((x Int)) (= x y)))\n";
    refused(&format!("{f}(define t () (forall ((x Int)) (f x)))"));
    // the argument is the let value: same thing
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (let ((y x)) (f y))))"
    ));
    // under a let that is never used, the argument is the inner x
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (let ((y x)) (forall ((x Int)) (f x)))))"
    ));
    // a binder of the body whose type depends on a parameter
    refused(
        "(define f ((w Int) (y (BitVec w))) (forall ((x (BitVec w))) (= x y)))
(define t () (forall ((x (BitVec 4))) (f 4 x)))",
    );
    // through another macro, whose body is f's applied
    refused(&format!(
        "{f}(define g ((z Int)) (and (P z) (f z)))\n(define t () (forall ((x Int)) (g x)))"
    ));
    // a let that stands for the macro
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (let ((h f)) (h x))))"
    ));
    // through a let in the body of the macro
    refused(
        "(define f ((y Int)) (let ((z y)) (forall ((x Int)) (= x z))))
(define t () (forall ((x Int)) (f x)))",
    );
    let e = cpc(&format!("{f}(define t () (forall ((x Int)) (f x)))")).unwrap_err();
    assert_eq!(
        e,
        "Error: t.cpc:4.36: Cannot apply f here: its argument 1 mentions the bound variable x, \
         which a binder in the body of f rebinds, so x would be captured\n"
    );
}

#[test]
fn a_macro_application_without_capture_is_read_as_ethos_reads_it() {
    let f = "(define f ((y Int)) (forall ((x Int)) (= x y)))\n";
    accepted(&format!("{f}(define t () (forall ((z Int)) (f z)))"));
    accepted(&format!("{f}(define t () (forall ((x Int)) (f 1)))"));
    accepted(&format!("{f}(define t () (f 1))"));
    // an argument that binds x itself
    accepted(&format!(
        "{f}(define t () (forall ((x Int)) (f (ite (forall ((x Int)) (P x)) 1 0))))"
    ));
    // the parameter does not occur under the binder
    accepted(
        "(define f ((y Int)) (and (P y) (forall ((x Int)) (P x))))
(define t () (forall ((x Int)) (f x)))",
    );
    accepted(
        "(define f ((a Bool)) (not a))
(define t () (forall ((x Int)) (f (P x))))",
    );
}

/// The binders of a macro's body are found on its term, so a variable list
/// given as a term counts there (logos, reading the body again, binds no
/// name for it and would capture).
#[test]
fn a_macro_body_binding_with_a_list_term_is_checked_too() {
    refused(
        "(define f ((y Int)) (forall (@list (@var \"x\" Int)) (= (@var \"x\" Int) y)))
(define t () (forall ((x Int)) (f x)))",
    );
}

/// A macro reached otherwise than by its name, here through `as`, is
/// applied to arguments that are taken to mention every variable in scope.
#[test]
fn a_macro_applied_through_as_is_checked_against_every_variable_in_scope() {
    let f = "(define f ((y Int)) (forall ((x Int)) (= x y)))\n";
    let e = cpc(&format!(
        "{f}(define t () (forall ((x Int)) ((as f Bool) x)))"
    ))
    .unwrap_err();
    assert!(e.contains("Cannot apply this macro here"), "{e}");
    refused(&format!(
        "{f}(define t () (forall ((x Int)) ((as f Bool) 1)))"
    ));
    accepted(&format!(
        "{f}(define t () (forall ((z Int)) ((as f Bool) z)))"
    ));
}

/// A binder of the body whose variable list is a parameter may bind
/// anything: an argument mentioning a bound variable is refused.
#[test]
fn a_variable_list_that_is_a_parameter_may_capture_anything() {
    let f = "(define f ((vs @List) (y Int)) (forall vs (P y)))\n";
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (f (@list (@var \"x\" Int)) x)))"
    ));
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (f (@list (@var \"z\" Int)) x)))"
    ));
    // even its own variable list, if that is a bound name
    refused(&format!(
        "{f}(define t () (forall ((x Int)) (f (@list x) 1)))"
    ));
    accepted(&format!(
        "{f}(define t () (forall ((x Int)) (f (@list (@var \"x\" Int)) 1)))"
    ));
}

/// The signature's macros are checked as the proof's are.
#[test]
fn the_signatures_macros_are_checked_too() {
    refused(
        "(define t () (forall ((@var.str_index String)) \
         ($str_reduction_pred_case_conv @var.str_index \"a\" true)))",
    );
    accepted("(define t () (forall ((s String)) ($str_reduction_pred_case_conv s \"a\" true)))");
}

/// A binder of a macro's body whose head is a parameter is a binder by the
/// term given for it; a head not known until the macro is applied for
/// another reason (an `eo::ite` choosing between binders) may become any
/// binder.
#[test]
fn a_binder_whose_head_is_a_parameter_may_capture_anything() {
    // the binder is the argument Q
    refused(
        "(define g ((Q (-> @List Bool Bool)) (a Int)) \
         (Q (@list (eo::var \"x\" Int)) (= (eo::var \"x\" Int) a)))
(define t () (forall ((x Int)) (g forall x)))",
    );
    refused(
        "(define g ((Q (-> @List Bool Bool)) (b Bool)) (Q (@list (eo::var \"x\" Int)) b))
(define t () (forall ((x Int)) (g forall (= x 0))))",
    );
    // the binder with its variable list is the argument Q
    let g = "(define g ((Q (-> Bool Bool)) (a Int)) (Q (= (eo::var \"x\" Int) a)))\n";
    refused(&format!(
        "{g}(define t () (forall ((x Int)) (g (_ forall (@list (eo::var \"x\" Int))) x)))"
    ));
    refused(&format!(
        "{g}(define t () (forall ((x Int)) (g (forall (@list (eo::var \"x\" Int))) x)))"
    ));
    // the binder is chosen by a parameter
    refused(
        "(define g ((c Bool) (a Int)) \
         (_ (eo::ite c forall exists) (@list (eo::var \"x\" Int)) (= (eo::var \"x\" Int) a)))
(define t () (forall ((x Int)) (g true x)))",
    );
    // a function parameter applied to a binder's term
    refused(
        "(define g ((h (-> Bool Bool)) (a Int)) (h (= (eo::var \"x\" Int) a)))
(define t () (forall ((x Int)) (g (forall (@list (eo::var \"x\" Int))) x)))",
    );
    // arguments that mention no bound variable are still accepted
    accepted(
        "(define g ((Q (-> @List Bool Bool)) (a Int)) \
         (Q (@list (eo::var \"x\" Int)) (= (eo::var \"x\" Int) a)))
(define t () (forall ((x Int)) (g forall 1)))",
    );
}

/// The head of a binder application is found through every application of
/// its spine: a binder taking two bodies, `(((b L) F) G)`, as a signature
/// may declare one (a proof may not, `logos_commands`).
#[test]
fn a_binder_with_two_bodies_is_seen() {
    let sig = "(declare-const myq (-> @List Bool Bool Bool) :binder @list)";
    let input = "(define f ((a Int)) (myq ((x Int)) true (= x a)))
(define t () (forall ((x Int)) (f x)))";
    let e = read_after(Options::cpc_checker(), sig, input)
        .map(|_| ())
        .unwrap_err();
    assert!(e.contains("would be captured"), "{e}");
    read_after(Options::default(), sig, input).unwrap();
    let ok = "(define f ((a Int)) (myq ((x Int)) true (= x a)))
(define t () (forall ((z Int)) (f z)))";
    let (s1, t1) = read_after(Options::cpc_checker(), sig, ok).unwrap();
    let (s2, t2) = read_after(Options::default(), sig, ok).unwrap();
    assert_eq!(s1.ck.show(t1), s2.ck.show(t2));
}

/// The error `pathos` gives for `input`, read as a proof; Ethos reads it.
#[track_caller]
fn refused_command(input: &str) -> String {
    let e = read(Options::cpc_checker(), input).map(|_| ()).unwrap_err();
    read(Options::default(), input).unwrap();
    e
}

/// `logos_commands`: a proof uses only the commands logos reads, and no
/// attributes on `declare-const` or `define`.
#[test]
fn a_proof_uses_only_the_commands_logos_reads() {
    let e = refused_command(
        "(program $p ((a Int)) :signature (Int) Bool ((($p a) (forall ((x Int)) (= x a)))))
(define t () (forall ((x Int)) ($p x)))",
    );
    assert_eq!(
        e,
        "Error: t.cpc:3.2: Cannot use program in a proof: pathos reads only the commands logos \
         reads (declare-const, declare-sort, declare-datatype, declare-datatypes, define, \
         include, reference, assume, assume-push, step and step-pop)\n"
    );
    for cmd in [
        "(declare-rule myr ((a Int)) :args (a) :conclusion (forall ((x Int)) (= x a)))",
        "(declare-parameterized-const c ((n Int)) Int)",
        "(declare-consts <numeral> Int)",
        "(echo \"a\")",
        "(set-option :print-dag false)",
    ] {
        let e = refused_command(&format!("{cmd}\n(define t () true)"));
        assert!(
            e.contains("pathos reads only the commands logos reads"),
            "{e}"
        );
    }
    for cmd in ["(exit)", "(reset)"] {
        let e = read(
            Options::cpc_checker(),
            &format!("{cmd}\n(define t () true)"),
        )
        .map(|_| ())
        .unwrap_err();
        assert!(
            e.contains("pathos reads only the commands logos reads"),
            "{e}"
        );
    }
    for cmd in [
        "(declare-const myq (-> @List Bool Bool Bool) :binder @list)",
        "(declare-const myl (-> Int Int Int) :right-assoc-nil 0)",
        "(define d () 1 :type Int)",
    ] {
        let e = refused_command(&format!("{cmd}\n(define t () true)"));
        assert!(e.contains("Cannot use attributes on"), "{e}");
    }
    // without attributes, as cvc5 writes them
    accepted("(declare-const c Int)\n(define d () (+ c 1))\n(define t () (= d 2))");
}

/// An application in a macro's body whose head is a parameter is a binder
/// only if the term given for that parameter is one, or may become one.
#[test]
fn a_parameter_at_the_head_binds_only_what_it_is_given() {
    let m = "(define m ((h (-> Int Bool)) (a Int)) (h a))\n";
    // a declared constant, an operator: no binder
    accepted(&format!("{m}(define t () (forall ((x Int)) (m P x)))"));
    accepted(&format!("{m}(define t () (forall ((x Int)) (m (Q 1) x)))"));
    accepted(&format!("{m}(define t () (m P 3))"));
    let mb = "(define mb ((h (-> Bool Bool)) (b Bool)) (h b))\n";
    accepted(&format!(
        "{mb}(define t () (forall ((x Int)) (mb not (P x))))"
    ));
    // a binder whose list does not have x
    accepted(&format!(
        "{mb}(define t () (forall ((x Int)) (mb (forall (@list (eo::var \"z\" Int))) (P x))))"
    ));
    // a binder whose list has x
    let e = cpc(&format!(
        "{mb}(define t () (forall ((x Int)) (mb (forall (@list (eo::var \"x\" Int))) (P x))))"
    ))
    .unwrap_err();
    assert!(
        e.contains("its argument 1, ") && e.contains("given for the parameter h"),
        "{e}"
    );
    refused(&format!(
        "{mb}(define t () (forall ((x Int)) (mb (forall (@list (eo::var \"x\" Int))) (P x))))"
    ));
    // a macro given for the parameter: a binder where its body is one
    let nb = "(define nb ((c Int)) (P c))\n";
    accepted(&format!("{m}{nb}(define t () (forall ((x Int)) (m nb x)))"));
    let bm = "(define bm ((c Int)) (forall ((x Int)) (= x c)))\n";
    refused(&format!("{m}{bm}(define t () (forall ((x Int)) (m bm x)))"));
    accepted(&format!("{m}{bm}(define t () (forall ((z Int)) (m bm z)))"));
}

/// A macro that gives its own parameter to another macro as the head: the
/// body is the other macro's, with the parameter at the head.
#[test]
fn a_parameter_given_on_as_a_head_is_followed() {
    let m = "(define m ((h (-> Int Bool)) (a Int)) (h a))
(define m2 ((k (-> Int Bool)) (b Int)) (and true (m k b)))
";
    accepted(&format!("{m}(define t () (forall ((x Int)) (m2 P x)))"));
    let bm = "(define bm ((c Int)) (forall ((x Int)) (= x c)))\n";
    refused(&format!(
        "{m}{bm}(define t () (forall ((x Int)) (m2 bm x)))"
    ));
    // a macro whose body applies its own parameter, given as the head
    let m3 = "(define ap ((h (-> Bool Bool)) (b Bool)) (h b))
(define m3 ((q (-> Bool Bool)) (b Bool)) (ap q b))
";
    accepted(&format!(
        "{m3}(define t () (forall ((x Int)) (m3 not (P x))))"
    ));
    refused(&format!(
        "{m3}(define t () (forall ((x Int)) (m3 (exists (@list (eo::var \"x\" Int))) (P x))))"
    ));
}
