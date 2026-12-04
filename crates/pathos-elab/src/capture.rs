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
//!   found on that term ([`Tracker::lambda_captures`]); an application
//!   whose head has parameters may become any binder, and is taken to
//!   capture anything. An argument of a
//!   direct application is read noting what it mentions, and is refused if
//!   one of those binders rebinds a variable it mentions. In other forms,
//!   `((as f T) a)` and the like, each argument is taken to mention every
//!   variable in scope.
//!
//! Variables are compared by name only, so an inner binder of the same name
//! and another type is refused too. That, and the over-approximations
//! above, can only refuse more, never accept a capture.

use std::collections::{HashMap, HashSet};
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Captures {
    /// The names (string literals) of the variables they bind.
    Names(Vec<Term>),
    /// Some binder's variables are not known until the macro is applied:
    /// any variable may be captured.
    All,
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
    positions: HashMap<Term, Vec<usize>>,
    /// What each name bound inside a term carries, innermost last.
    carries: HashMap<String, Vec<Carry>>,
    /// The names given an entry in `carries`, in order, to undo.
    carries_log: Vec<String>,
    scopes: Vec<ScopeMark>,
    /// The bound variables mentioned by the terms being read with
    /// [`Tracker::begin_term`], innermost last; empty when none is.
    used: Vec<HashSet<Term>>,
    /// [`Tracker::lambda_captures`], for each macro.
    lambdas: HashMap<Term, Rc<[Captures]>>,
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
            self.used.push(HashSet::new());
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
    fn merge_used(&mut self, mut inner: HashSet<Term>) {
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
        self.used.push(HashSet::new());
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

    /// Checks an application of the macro `lambda` to arguments that
    /// mention `args` (each `None`: unknown, so every variable in scope).
    pub(crate) fn check_application(
        &mut self,
        ck: &Checker,
        lambda: Term,
        args: &[Option<Rc<[Term]>>],
    ) -> Result<(), (usize, Capture)> {
        let caps = self.lambda_captures(ck, lambda);
        for (i, (cap, vars)) in caps.iter().zip(args).enumerate() {
            let in_scope;
            let vars: &[Term] = match vars {
                Some(vs) => vs,
                None => {
                    in_scope = self.binders.clone();
                    &in_scope
                }
            };
            let hit = match cap {
                Captures::All => vars.first().copied(),
                Captures::Names(names) => vars
                    .iter()
                    .copied()
                    .find(|&x| names.contains(&var_name(ck, x))),
            };
            if let Some(x) = hit {
                return Err((
                    i,
                    Capture {
                        var: show_name(ck, var_name(ck, x)),
                    },
                ));
            }
        }
        Ok(())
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

/// The variables bound by `t`, if it may be a binder application. Its
/// head is found by following the heads of its applications (`(b L F ...)`,
/// `((b L) F)`, `(((b L) F) G)`, ...). For a head with the `:binder` or
/// `:let-binder` attribute, the variables of `L`, its first argument.
/// `Some(None)` if the variables are not known until the macro is applied:
/// `L` has parameters, or the head itself does (a parameter, or an
/// `eo::ite` choosing between binders), so that it may become any binder.
fn bound_by(ck: &Checker, t: Term) -> Option<Option<Vec<Term>>> {
    if ck.store.kind(t) != Kind::APPLY || ck.store.num_children(t) < 2 {
        return None;
    }
    // the innermost application of the spine, and the head
    let mut app = t;
    loop {
        let hd = ck.store.child(app, 0);
        if ck.store.kind(hd) == Kind::APPLY && ck.store.num_children(hd) >= 1 {
            app = hd;
        } else {
            break;
        }
    }
    let hd = ck.store.child(app, 0);
    if !ck.store.is_ground(hd) {
        return Some(None);
    }
    if !matches!(ck.attribute_kind(hd), Attr::Binder | Attr::LetBinder) {
        return None;
    }
    let list = if ck.store.num_children(app) >= 2 {
        ck.store.child(app, 1)
    } else {
        // `((b) L ...)`: the first argument is in the next application out
        let mut outer = t;
        loop {
            let inner = ck.store.child(outer, 0);
            if inner == app {
                break;
            }
            outer = inner;
        }
        ck.store.child(outer, 1)
    };
    if !ck.store.is_ground(list) {
        return Some(None);
    }
    // every variable in the list, those of let-binder values included
    let mut names = Vec::new();
    let mut seen = HashSet::new();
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
    Some(Some(names))
}

/// [`Tracker::lambda_captures`], computed.
fn captures_of(ck: &Checker, lambda: Term) -> Vec<Captures> {
    let params = ck.store.children(ck.store.child(lambda, 0)).to_vec();
    let body = ck.store.child(lambda, 1);
    let index: HashMap<Term, usize> = params.iter().enumerate().map(|(i, &p)| (p, i)).collect();
    let mut caps: Vec<Option<HashSet<Term>>> = vec![Some(HashSet::new()); params.len()];
    // The parameters occurring in each subterm, computed bottom-up over the
    // body's DAG; ground subterms have none.
    let mut occ: HashMap<Term, Rc<[usize]>> = HashMap::new();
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
        if !here.is_empty()
            && let Some(bound) = bound_by(ck, cur)
        {
            for &i in &here {
                match (&bound, &mut caps[i]) {
                    (None, c) => *c = None,
                    (Some(_), None) => {}
                    (Some(names), Some(set)) => set.extend(names.iter().copied()),
                }
            }
        }
        occ.insert(cur, here.into());
    }
    caps.into_iter()
        .map(|c| match c {
            None => Captures::All,
            Some(set) => {
                let mut names: Vec<Term> = set.into_iter().collect();
                names.sort();
                Captures::Names(names)
            }
        })
        .collect()
}
