//! Refusing capture (`Options::refuse_capture`, only `pathos` sets it).
//!
//! A bound variable is `(eo::var "x" T)`, one term for each name and type,
//! and `let` and the application of a `define` with parameters put a term in
//! place without renaming. A `let` value or macro argument that mentions a
//! bound `x`, put under a binder that rebinds `x`, is therefore captured by
//! it: `(forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y))))` would
//! be `(forall ((x Int)) (forall ((x Int)) (= x x)))`. SMT-LIB renames the
//! inner variable. A checker cannot, since a step's conclusion has to match
//! the assumptions as written, so the input is refused instead, as logos
//! does (cvc5/logos#552).
//!
//! The tracking is lexical, as in logos's parser (`State.carries`,
//! `noteUse`):
//!
//! - Each name a binder binds carries its variable; each `let` name carries
//!   the bound variables its value mentions, found by noting, while the
//!   value is read, which names it uses ([`Tracker::begin_term`]). A
//!   variable bound inside the value is not free in it, and is dropped when
//!   its binder ends.
//! - A name carrying a variable `x`, used under a binder entered since the
//!   name was bound that rebinds `x`, is refused ([`Tracker::note_use`]).
//! - A macro's body was read where it was defined, and is a term by now: for
//!   each parameter, the binders around its occurrences in the body are
//!   found on that term ([`Tracker::lambda_captures`]). An application
//!   whose head is another parameter is a binder or not by the term the
//!   macro is applied to for it ([`classify_head`]); one whose head is not
//!   ground for another reason may become any binder. An argument of a
//!   direct application is read noting what it mentions, and is refused if
//!   one of those binders rebinds a variable it mentions. In other forms,
//!   `((as f T) a)` and the like, each argument is taken to mention every
//!   variable in scope.
//!
//! Variables are compared by name only, so an inner binder of the same name
//! and another type is refused too. That, and the over-approximations
//! above, can only refuse more, never accept a capture.

use std::collections::HashMap;

use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

use pathos_check::{Attr, Checker};
use pathos_term::{Kind, Term};

/// What a name bound inside a term stands for, as far as capture goes.
#[derive(Clone)]
enum Carry {
    /// A variable a binder binds.
    Var(Term),
    /// A `let` value: the bound variables it mentions, and the number of
    /// binders enclosing the `let`.
    Let(Rc<[Term]>, usize),
}

/// The binders around the occurrences of one parameter in a macro's body.
#[derive(Clone, Debug, Default)]
pub(crate) struct Captures {
    /// Some binder's variables are not known until the macro is applied:
    /// any variable may be captured.
    all: bool,
    /// The names (string literals) of the variables they bind.
    names: Vec<Term>,
    /// The applications around the occurrences whose head is another
    /// parameter: they are binders, or not, by the term the macro is applied
    /// to there.
    heads: Vec<HeadUse>,
}

/// An application `(h t1 ... tn)` in a macro's body whose head `h` (at the
/// end of its spine of applications) is the macro's parameter `head`, around
/// an occurrence of a parameter in `ti`, `i` = `pos`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct HeadUse {
    head: usize,
    pos: usize,
    args: Rc<[Term]>,
}

/// What a term put at the head of an application may be.
enum HeadValue {
    /// Not a binder, and nothing that becomes one.
    NotBinder,
    /// A binder (`:binder` or `:let-binder`), with its variable list if the
    /// term gives it (`(forall L)`).
    Binder(Option<Term>),
    /// A macro, which is a binder where its body is one.
    Macro(Term),
    /// Not known: it may become any binder.
    Unknown,
}

/// A refused application of a macro.
pub(crate) struct Refusal {
    /// The argument that would be captured, from 0.
    pub(crate) arg: usize,
    pub(crate) capture: Capture,
    /// If the binder is the term given for a parameter that the body
    /// applies: that argument (from 0), the parameter's name and the term.
    pub(crate) via: Option<(usize, String, String)>,
}

/// What a scope changed, to undo when it ends.
struct ScopeMark {
    carries_log_len: usize,
    binders_len: usize,
    /// The scope opened a set in `used`.
    used_open: bool,
}

/// The state of the tracking; part of the parsing state.
#[derive(Default)]
pub(crate) struct Tracker {
    /// The variables bound by the enclosing binders, outermost first.
    binders: Vec<Term>,
    /// For each variable name, its positions in `binders`, innermost last.
    positions: FxHashMap<Term, Vec<usize>>,
    /// What each name bound inside a term carries, innermost last.
    carries: HashMap<String, Vec<Carry>>,
    /// The names given an entry in `carries`, in order, to undo.
    carries_log: Vec<String>,
    scopes: Vec<ScopeMark>,
    /// The bound variables mentioned by the terms being read with
    /// [`Tracker::begin_term`], innermost last; empty when none is.
    used: Vec<FxHashSet<Term>>,
    /// [`Tracker::lambda_captures`], for each macro.
    lambdas: FxHashMap<Term, Rc<[Captures]>>,
}

/// A use that would capture a variable.
pub(crate) struct Capture {
    /// The variable's name.
    pub(crate) var: String,
}

fn var_name(ck: &Checker, v: Term) -> Term {
    ck.store.child(v, 0)
}

/// The name of a variable, for messages.
pub(crate) fn show_name(ck: &Checker, name: Term) -> String {
    match ck.store.lit(name) {
        Some(l) => l.to_string(),
        None => ck.show(name),
    }
}

impl Tracker {
    /// Forgets everything but the macros' captures, after an error or a
    /// `reset`.
    pub(crate) fn clear(&mut self) {
        let lambdas = std::mem::take(&mut self.lambdas);
        *self = Tracker {
            lambdas,
            ..Tracker::default()
        };
    }

    pub(crate) fn push_scope(&mut self) {
        let used_open = !self.used.is_empty();
        if used_open {
            self.used.push(FxHashSet::default());
        }
        self.scopes.push(ScopeMark {
            carries_log_len: self.carries_log.len(),
            binders_len: self.binders.len(),
            used_open,
        });
    }

    pub(crate) fn pop_scope(&mut self, ck: &Checker) {
        let Some(mark) = self.scopes.pop() else {
            return;
        };
        if mark.used_open
            && let Some(mut inner) = self.used.pop()
        {
            // the variables bound here are not free outside
            for &v in &self.binders[mark.binders_len.min(self.binders.len())..] {
                inner.remove(&v);
            }
            self.merge_used(inner);
        }
        while self.binders.len() > mark.binders_len {
            let Some(v) = self.binders.pop() else { break };
            let name = var_name(ck, v);
            if let Some(ps) = self.positions.get_mut(&name) {
                ps.pop();
                if ps.is_empty() {
                    self.positions.remove(&name);
                }
            }
        }
        while self.carries_log.len() > mark.carries_log_len {
            let Some(name) = self.carries_log.pop() else {
                break;
            };
            if let Some(cs) = self.carries.get_mut(&name) {
                cs.pop();
                if cs.is_empty() {
                    self.carries.remove(&name);
                }
            }
        }
    }

    /// Adds `inner` to the innermost set of `used`, if there is one.
    fn merge_used(&mut self, mut inner: FxHashSet<Term>) {
        if let Some(outer) = self.used.last_mut() {
            if inner.len() > outer.len() {
                std::mem::swap(&mut inner, outer);
            }
            outer.extend(inner);
        }
    }

    fn push_carry(&mut self, name: &str, c: Carry) {
        self.carries.entry(name.to_string()).or_default().push(c);
        self.carries_log.push(name.to_string());
    }

    /// `name` is bound to the variable `v` by a binder, in the current
    /// scope.
    pub(crate) fn bind_var(&mut self, ck: &Checker, name: &str, v: Term) {
        let pos = self.binders.len();
        self.binders.push(v);
        self.positions.entry(var_name(ck, v)).or_default().push(pos);
        self.push_carry(name, Carry::Var(v));
    }

    /// `name` is bound to a `let` value mentioning `vars`, in the current
    /// scope.
    pub(crate) fn bind_let(&mut self, name: &str, vars: Rc<[Term]>) {
        let depth = self.binders.len();
        self.push_carry(name, Carry::Let(vars, depth));
    }

    /// Starts reading a term whose bound variables are wanted.
    pub(crate) fn begin_term(&mut self) {
        self.used.push(FxHashSet::default());
    }

    /// Ends what [`Tracker::begin_term`] began: the bound variables the
    /// term mentions. They count for the enclosing term too.
    pub(crate) fn end_term(&mut self) -> Rc<[Term]> {
        let inner = self.used.pop().unwrap_or_default();
        let mut vars: Vec<Term> = inner.iter().copied().collect();
        vars.sort();
        self.merge_used(inner);
        vars.into()
    }

    /// A use of `name`, which is bound to `v`. Refused if `name` stands for
    /// a term mentioning a variable that a binder entered since `name` was
    /// bound rebinds. `resolving`: the use is the head of an application or
    /// the symbol of an `as`, where an overloaded `v` is resolved among the
    /// terms bound under its overload name (`Checker::mk_expr`), so all of
    /// those count, the shadowed ones included.
    pub(crate) fn note_use(
        &mut self,
        ck: &Checker,
        name: &str,
        v: Term,
        resolving: bool,
    ) -> Result<(), Capture> {
        let overload = if resolving { ck.overload_name(v) } else { None };
        let mut considered: Vec<&Carry> = Vec::new();
        if let Some(cs) = self.carries.get(name) {
            if overload.is_some() {
                considered.extend(cs.iter());
            } else if let Some(c) = cs.last() {
                considered.push(c);
            }
        }
        if let Some(on) = overload
            && on != name
            && let Some(cs) = self.carries.get(on)
        {
            considered.extend(cs.iter());
        }
        if considered.is_empty() {
            return Ok(());
        }
        let mut mentioned: Vec<Term> = Vec::new();
        for c in considered {
            match c {
                Carry::Var(x) => mentioned.push(*x),
                Carry::Let(vars, depth) => {
                    if self.binders.len() > *depth {
                        for &x in vars.iter() {
                            let rebound = self
                                .positions
                                .get(&var_name(ck, x))
                                .and_then(|ps| ps.last())
                                .is_some_and(|&p| p >= *depth);
                            if rebound {
                                return Err(Capture {
                                    var: show_name(ck, var_name(ck, x)),
                                });
                            }
                        }
                    }
                    mentioned.extend(vars.iter().copied());
                }
            }
        }
        if let Some(used) = self.used.last_mut() {
            used.extend(mentioned);
        }
        Ok(())
    }

    /// The macros (`LAMBDA` terms) an application headed by `hd` may reduce
    /// with `nargs` arguments (`Checker::mk_expr`): `hd` itself, the
    /// overloads it is resolved among, or those of `f` in `(as f T)`.
    pub(crate) fn macro_candidates(ck: &Checker, hd: Term, nargs: usize) -> Vec<Term> {
        let mut heads = vec![hd];
        if ck.store.kind(hd) == Kind::AS_RETURN && ck.store.num_children(hd) == 2 {
            heads.push(ck.store.child(hd, 0));
        }
        let mut cands = Vec::new();
        for h in heads {
            if ck.store.kind(h) == Kind::LAMBDA {
                cands.push(h);
            }
            if let Some(on) = ck.overload_name(h) {
                cands.extend(
                    ck.overloads_of(on)
                        .iter()
                        .copied()
                        .filter(|&o| ck.store.kind(o) == Kind::LAMBDA),
                );
            }
        }
        cands.retain(|&l| ck.store.num_children(ck.store.child(l, 0)) == nargs);
        cands.sort();
        cands.dedup();
        cands
    }

    /// Checks an application of the macro `lambda` to the terms `terms`,
    /// which mention `args` (each `None`: unknown, so every variable in
    /// scope).
    pub(crate) fn check_application(
        &mut self,
        ck: &Checker,
        lambda: Term,
        terms: &[Term],
        args: &[Option<Rc<[Term]>>],
    ) -> Result<(), Refusal> {
        let caps = self.lambda_captures(ck, lambda);
        let params = ck.store.children(ck.store.child(lambda, 0)).to_vec();
        for (i, (cap, vars)) in caps.iter().zip(args).enumerate() {
            let in_scope;
            let vars: &[Term] = match vars {
                Some(vs) => vs,
                None => {
                    in_scope = self.binders.clone();
                    &in_scope
                }
            };
            if vars.is_empty() {
                continue;
            }
            let refuse = |x: Term, via| Refusal {
                arg: i,
                capture: Capture {
                    var: show_name(ck, var_name(ck, x)),
                },
                via,
            };
            if let Some(x) = hit(ck, cap.all, &cap.names, vars) {
                return Err(refuse(x, None));
            }
            for hu in &cap.heads {
                let Some(&value) = terms.get(hu.head) else {
                    return Err(refuse(vars[0], None));
                };
                let (all, names) = self.head_binds(ck, value, hu, 0);
                if let Some(x) = hit(ck, all, &names, vars) {
                    let pname = ck
                        .store
                        .symbol_name(params[hu.head])
                        .unwrap_or_default()
                        .to_string();
                    return Err(refuse(x, Some((hu.head, pname, ck.show(value)))));
                }
            }
        }
        Ok(())
    }

    /// What the application `hu` binds when the macro's parameter at its
    /// head is given `value`: everything, or the variables named. `depth`
    /// counts the macros given as heads followed so far.
    fn head_binds(
        &mut self,
        ck: &Checker,
        value: Term,
        hu: &HeadUse,
        depth: usize,
    ) -> (bool, Vec<Term>) {
        match classify_head(ck, value) {
            HeadValue::NotBinder => (false, Vec::new()),
            HeadValue::Unknown => (true, Vec::new()),
            HeadValue::Binder(list) => {
                // the list the term gives, or else the application's first
                // argument
                match list.or_else(|| hu.args.first().copied()) {
                    Some(l) if ck.store.is_ground(l) => (false, variables_in(ck, l)),
                    _ => (true, Vec::new()),
                }
            }
            HeadValue::Macro(m) => {
                // A macro at the head stays unapplied, since evaluation does
                // not reduce macros; it is taken to be applied all the same,
                // to the application's arguments, if they are as many.
                let nparams = ck.store.num_children(ck.store.child(m, 0));
                if nparams != hu.args.len() {
                    return (false, Vec::new());
                }
                if depth > 16 {
                    return (true, Vec::new());
                }
                let caps = self.lambda_captures(ck, m);
                let cap = &caps[hu.pos];
                let mut all = cap.all;
                let mut names = cap.names.clone();
                for inner in &cap.heads {
                    let Some(&v) = hu.args.get(inner.head) else {
                        return (true, Vec::new());
                    };
                    let (a, ns) = self.head_binds(ck, v, inner, depth + 1);
                    all |= a;
                    names.extend(ns);
                }
                (all, names)
            }
        }
    }

    /// For each parameter of the macro `lambda`, the binders of its body
    /// around its occurrences. Found on the term, once for each macro.
    fn lambda_captures(&mut self, ck: &Checker, lambda: Term) -> Rc<[Captures]> {
        if let Some(c) = self.lambdas.get(&lambda) {
            return c.clone();
        }
        let caps: Rc<[Captures]> = captures_of(ck, lambda).into();
        self.lambdas.insert(lambda, caps.clone());
        caps
    }
}

/// The first variable of `vars` whose name a binder binds: any, with
/// `all`, or one of `names`.
fn hit(ck: &Checker, all: bool, names: &[Term], vars: &[Term]) -> Option<Term> {
    if all {
        return vars.first().copied();
    }
    vars.iter()
        .copied()
        .find(|&x| names.contains(&var_name(ck, x)))
}

/// The head of `t` at the end of its spine of applications, and the
/// arguments along it in order: `(((h a) b) c)` and `(h a b c)` give `h`
/// and `[a, b, c]`.
fn spine(ck: &Checker, t: Term) -> (Term, Vec<Term>) {
    let mut apps = Vec::new();
    let mut cur = t;
    while ck.store.kind(cur) == Kind::APPLY && ck.store.num_children(cur) >= 1 {
        apps.push(cur);
        cur = ck.store.child(cur, 0);
    }
    let mut args = Vec::new();
    for &a in apps.iter().rev() {
        args.extend_from_slice(&ck.store.children(a)[1..]);
    }
    (cur, args)
}

/// The names of the variables in `list`, those of let-binder values
/// included.
fn variables_in(ck: &Checker, list: Term) -> Vec<Term> {
    let mut names = Vec::new();
    let mut seen = FxHashSet::default();
    let mut stack = vec![list];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if ck.store.kind(cur) == Kind::VARIABLE && ck.store.num_children(cur) == 2 {
            names.push(var_name(ck, cur));
        } else {
            stack.extend_from_slice(ck.store.children(cur));
        }
    }
    names
}

fn is_binder(ck: &Checker, h: Term) -> bool {
    matches!(ck.attribute_kind(h), Attr::Binder | Attr::LetBinder)
}

/// What `v`, a term given for a parameter a macro's body applies, is.
fn classify_head(ck: &Checker, v: Term) -> HeadValue {
    // a macro has its parameters, and is not ground
    if ck.store.kind(v) == Kind::LAMBDA {
        return HeadValue::Macro(v);
    }
    if !ck.store.is_ground(v) || ck.store.is_evaluatable(v) {
        return HeadValue::Unknown;
    }
    let (h, args) = spine(ck, v);
    if is_binder(ck, h) {
        return HeadValue::Binder(args.first().copied());
    }
    match ck.store.kind(h) {
        // a declared or builtin symbol, or a literal: not a binder, and
        // nothing that evaluation turns into one
        Kind::CONST | Kind::BUILTIN_CONST | Kind::Lit(_) => HeadValue::NotBinder,
        Kind::VARIABLE => HeadValue::NotBinder,
        _ => HeadValue::Unknown,
    }
}

/// What a subterm of a macro's body binds, for the parameters in it.
enum Bound {
    /// The variables named.
    Names(Vec<Term>),
    /// Any variable: the binder's variables, or its head, are not known
    /// until the macro is applied.
    All,
    /// It is an application whose head is the parameter given, applied to
    /// these arguments: a binder or not by the term given for it.
    Head(Term, Vec<Term>),
}

/// What `t` binds, if it may be a binder application. Its head is found by
/// following the heads of its applications (`(b L F ...)`, `((b L) F)`,
/// `(((b L) F) G)`, ...). A head with the `:binder` or `:let-binder`
/// attribute binds the variables of `L`, its first argument (all, if `L` has
/// parameters). A head that is a parameter is a binder or not by the term
/// given for it ([`Bound::Head`]); one that is not ground for another
/// reason (an `eo::ite` choosing between binders) may become any binder.
fn bound_by(ck: &Checker, t: Term) -> Option<Bound> {
    if ck.store.kind(t) != Kind::APPLY || ck.store.num_children(t) < 2 {
        return None;
    }
    let (hd, args) = spine(ck, t);
    if ck.store.kind(hd) == Kind::PARAM {
        return Some(Bound::Head(hd, args));
    }
    if !ck.store.is_ground(hd) {
        return Some(Bound::All);
    }
    if !is_binder(ck, hd) {
        return None;
    }
    match args.first() {
        Some(&list) if ck.store.is_ground(list) => Some(Bound::Names(variables_in(ck, list))),
        _ => Some(Bound::All),
    }
}

/// [`Tracker::lambda_captures`], computed.
fn captures_of(ck: &Checker, lambda: Term) -> Vec<Captures> {
    let params = ck.store.children(ck.store.child(lambda, 0)).to_vec();
    let body = ck.store.child(lambda, 1);
    let index: FxHashMap<Term, usize> = params.iter().enumerate().map(|(i, &p)| (p, i)).collect();
    let mut caps: Vec<Captures> = vec![Captures::default(); params.len()];
    let mut names: Vec<FxHashSet<Term>> = vec![FxHashSet::default(); params.len()];
    // The parameters occurring in each subterm, computed bottom-up over the
    // body's DAG; ground subterms have none.
    let mut occ: FxHashMap<Term, Rc<[usize]>> = FxHashMap::default();
    let mut stack = vec![(body, false)];
    while let Some((cur, done)) = stack.pop() {
        if ck.store.is_ground(cur) || (!done && occ.contains_key(&cur)) {
            continue;
        }
        if let Some(&i) = index.get(&cur) {
            occ.insert(cur, [i].into());
            continue;
        }
        let children = ck.store.children(cur);
        if !done {
            stack.push((cur, true));
            for &c in children {
                if !occ.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let mut here: Vec<usize> = Vec::new();
        for c in children {
            if let Some(o) = occ.get(c) {
                here.extend(o.iter().copied());
            }
        }
        here.sort_unstable();
        here.dedup();
        if !here.is_empty() {
            match bound_by(ck, cur) {
                None => {}
                Some(Bound::All) => {
                    for &i in &here {
                        caps[i].all = true;
                    }
                }
                Some(Bound::Names(ns)) => {
                    for &i in &here {
                        names[i].extend(ns.iter().copied());
                    }
                }
                Some(Bound::Head(h, args)) => {
                    let Some(&head) = index.get(&h) else {
                        // a parameter of something else, as an implicit one
                        for &i in &here {
                            caps[i].all = true;
                        }
                        occ.insert(cur, here.into());
                        continue;
                    };
                    let args: Rc<[Term]> = args.into();
                    for (pos, &a) in args.iter().enumerate() {
                        let Some(o) = occ.get(&a).cloned() else {
                            continue;
                        };
                        for &i in o.iter() {
                            let hu = HeadUse {
                                head,
                                pos,
                                args: args.clone(),
                            };
                            if !caps[i].heads.contains(&hu) {
                                caps[i].heads.push(hu);
                            }
                        }
                    }
                }
            }
        }
        occ.insert(cur, here.into());
    }
    for (c, ns) in caps.iter_mut().zip(names) {
        c.names = ns.into_iter().collect();
        c.names.sort();
    }
    caps
}
