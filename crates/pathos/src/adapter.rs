//! From pathos's front end to the compiled checker.
//!
//! The front end (`pathos-elab`) reads the proof against CPC as it reads
//! any proof: it resolves names, desugars applications by the operators'
//! attributes, computes nil terminators and types every term. The
//! [`Adapter`] is a plugin of that front end. It is told of each
//! assumption and each step, and instead of letting the interpreter check
//! the step it writes down, in the compiled checker's [`Store`], what
//! logos's parser hands logos's checker: the list of assumptions and the
//! list of commands. [`Built::check`] then runs the compiled checker once.
//!
//! Only the interface the generator documents is used (the stage's
//! `README.md`, "Using the artifact in Pathos"): `Store::literal`,
//! `boolean`, `numeral`, `apply`, `raw`, `named`/`construct`,
//! `Constructor::from_name`, `check_proof`, and `Limits`.

use std::cell::RefCell;
// The adapter's tables are keyed by handles (and small tuples of them), and
// they are looked up for every distinct term of a proof: `rustc-hash`'s
// FxHash (rustc's own hasher, no `unsafe` code) costs a fraction of std's
// SipHash, whose resistance to chosen collisions buys nothing here, since a
// handle is a creation index the input does not choose.
use rustc_hash::FxHashMap as HashMap;
use std::rc::Rc;

use pathos_compiled_checker as cc;
use pathos_compiled_checker::{Constructor, Limits, Store, Verdict};
use pathos_elab::{Plugin, State, StepResult};
use pathos_syntax::{Error, Result};
use pathos_term::{Kind, Lit, NodeKind, SymbolKind, Term};

/// A term of the compiled checker's store.
type CTerm = cc::Term;

/// The input cannot be given to the compiled checker.
fn unsupported(what: impl std::fmt::Display) -> Error {
    Error::plain(format!("pathos does not read this proof: {what}"))
}

/// The compiled checker refused a term the adapter built. Bad shapes and
/// exhausted limits are errors there, never an acceptance.
fn refused(e: cc::CheckError) -> Error {
    Error::plain(format!("the compiled checker refused its input: {e}"))
}

/// What a term is made of, for the conversion. The shapes without terms
/// of their own are made of the term's children, read from the front end's
/// store when they are needed, so that most terms are converted without
/// copying their children.
enum Shape {
    /// Built from the term alone.
    Leaf,
    /// A curried application of the first child to the others.
    Apply,
    /// A function type: the children are the arguments, then the result.
    Fun,
    /// An indexed operator applied to the children after the first: the
    /// first `n` of them are its indices, and it is applied to the rest.
    Indexed(Constructor, usize),
    /// `(eo::var name type)`, whose children are the name and the type.
    Var,
    /// A constant the proof declares, with its type.
    UConst(Term),
    /// Already a term of the store.
    Done(CTerm),
    /// A term of the store applied to arguments.
    Headed(CTerm, Vec<Term>),
    /// An indexed operator whose index is a term of the store, applied to
    /// the rest.
    IndexedDone(Constructor, CTerm, Vec<Term>),
}

/// The store's terms for the front-end terms converted so far.
trait Memo {
    fn get(&self, t: Term) -> Option<CTerm>;
    fn insert(&mut self, t: Term, c: CTerm);
    fn contains(&self, t: Term) -> bool {
        self.get(t).is_some()
    }
}

impl Memo for HashMap<Term, CTerm> {
    fn get(&self, t: Term) -> Option<CTerm> {
        HashMap::get(self, &t).copied()
    }
    fn insert(&mut self, t: Term, c: CTerm) {
        HashMap::insert(self, t, c);
    }
}

/// A table by handle. The conversion of a proof meets most of the proof's
/// terms, and the front end's handles are its creation indices, so a vector
/// that holds an entry for each takes no more room than a hash map of the
/// same entries, and is looked up without hashing and with the terms of
/// one command close together.
struct ByHandle<T>(Vec<Option<T>>);

impl<T: Copy> ByHandle<T> {
    fn new() -> Self {
        ByHandle(Vec::new())
    }
    fn get(&self, t: Term) -> Option<T> {
        self.0.get(t.id() as usize).copied().flatten()
    }
    fn insert(&mut self, t: Term, v: T) {
        let i = t.id() as usize;
        if i >= self.0.len() {
            self.0.resize(i + 1, None);
        }
        self.0[i] = Some(v);
    }
}

impl Memo for ByHandle<CTerm> {
    fn get(&self, t: Term) -> Option<CTerm> {
        ByHandle::get(self, t)
    }
    fn insert(&mut self, t: Term, c: CTerm) {
        ByHandle::insert(self, t, c);
    }
}

/// A datatype of a parametric block, as declared.
struct Template {
    /// The block it was declared in, by number.
    block: usize,
    name: String,
    /// Its parameters, if a field mentions them.
    params: Vec<Term>,
    /// Its constructors, each with its selectors.
    constructors: Vec<(Term, Vec<Term>)>,
}

/// What a symbol of a parametric block is.
#[derive(Copy, Clone)]
enum Role {
    Constructor(usize),
    Selector(usize, usize),
}

/// A parametric datatype at given type arguments.
type InstanceKey = (Term, Vec<Term>);

/// The terms of an instance: its sort, its constructors and their
/// selectors.
struct Instance {
    sort: CTerm,
    constructors: Vec<CTerm>,
    selectors: Vec<Vec<CTerm>>,
}

/// What the adapter has written down so far.
pub struct Built {
    store: Store,
    caching: bool,
    /// How deep the checker's functions may nest (`Limits::depth`).
    depth: u32,
    /// Symbols of the signature have identifiers below this.
    boundary: u32,
    /// The store's term for each front-end term converted so far.
    memo: ByHandle<CTerm>,
    /// The sorts, constructors and selectors of the proof's datatypes.
    datatypes: HashMap<Term, CTerm>,
    /// The parametric datatypes, by their symbols, and what their
    /// constructors and selectors are.
    templates: HashMap<Term, Template>,
    roles: HashMap<Term, Role>,
    /// The head and the first argument of the applications asked about
    /// (see `head`).
    heads: ByHandle<(Term, Option<Term>)>,
    /// The generated constructors of the signature's symbols met so far.
    constructors: ByHandle<Constructor>,
    /// The constants of the proof rules met so far, by rule.
    rules: HashMap<Term, CTerm>,
    /// The native numerals made so far, by value.
    nats: Vec<Option<CTerm>>,
    next_block: usize,
    /// The instances built so far, numbered as logos numbers them.
    instances: HashMap<InstanceKey, Instance>,
    next_instance: usize,
    /// The instances whose declaration is being built: inside it they are
    /// references by name.
    building: HashMap<InstanceKey, CTerm>,
    /// The sorts and constants the proof declares, by their front-end
    /// terms. They are numbered as they are first used, and a term must
    /// keep its number whichever conversion meets it.
    declared: HashMap<Term, CTerm>,
    /// Symbols the adapter cannot represent, and why.
    refused_symbols: HashMap<Term, &'static str>,
    next_const: u32,
    next_sort: u32,
    /// The assumptions, in the order of the file.
    assumptions: Vec<CTerm>,
    commands: Vec<CTerm>,
    /// What each command is in the proof, for `--explain`.
    labels: Vec<String>,
    /// The formulas the checker's state will hold, oldest first, and where
    /// each formula stands in it.
    stack: Vec<Term>,
    positions: HashMap<Term, Vec<usize>>,
    /// The heights at which `assume-push` commands stand.
    push_heights: Vec<usize>,
    /// A step without a stated conclusion was left to the interpreter; the
    /// name it binds next tells what it proved. True for `step-pop`.
    pending_step: Option<bool>,
}

impl Built {
    fn new(boundary: u32, caching: bool) -> Built {
        let limits = Limits {
            terms: u32::MAX,
            calls: u64::MAX,
            // the checker's own default: what its stack is sized for
            depth: Limits::default().depth,
            // and the numbers its stack, and this thread's, are sized for
            bits: Limits::default().bits,
        };
        let mut store = Store::new(limits);
        store.set_caching(caching);
        Built {
            store,
            caching,
            depth: limits.depth,
            boundary,
            memo: ByHandle::new(),
            datatypes: HashMap::default(),
            declared: HashMap::default(),
            templates: HashMap::default(),
            roles: HashMap::default(),
            next_block: 0,
            instances: HashMap::default(),
            next_instance: 0,
            building: HashMap::default(),
            refused_symbols: HashMap::default(),
            heads: ByHandle::new(),
            constructors: ByHandle::new(),
            rules: HashMap::default(),
            nats: Vec::new(),
            next_const: 0,
            next_sort: 0,
            assumptions: Vec::new(),
            commands: Vec::new(),
            labels: Vec::new(),
            stack: Vec::new(),
            positions: HashMap::default(),
            push_heights: Vec::new(),
            pending_step: None,
        }
    }

    fn named(&mut self, name: &str, args: &[CTerm]) -> Result<CTerm> {
        self.store.named(name, args).map_err(refused)
    }

    fn raw_nat(&mut self, n: usize) -> Result<CTerm> {
        // Premise indices repeat from step to step: the store's term for
        // each is kept (the store would find it again, after building the
        // number and hashing it).
        if let Some(&Some(c)) = self.nats.get(n) {
            return Ok(c);
        }
        let c = self
            .store
            .raw(cc::Lit::Numeral(cc::Integer::from(n)))
            .map_err(refused)?;
        if n < 1 << 20 {
            if n >= self.nats.len() {
                self.nats.resize(n + 1, None);
            }
            self.nats[n] = Some(c);
        }
        Ok(c)
    }

    /// A datatype's name as logos keeps it: a leading dot is doubled, so
    /// that no name of the proof is the name of an instance.
    fn raw_name(&mut self, name: &str) -> Result<CTerm> {
        if name.starts_with('.') {
            self.raw_string(&format!(".{name}"))
        } else {
            self.raw_string(name)
        }
    }

    fn raw_string(&mut self, name: &str) -> Result<CTerm> {
        let points = name.chars().map(u32::from).collect();
        self.store
            .raw(cc::Lit::Str(cc::EoString::from_code_points(points)))
            .map_err(refused)
    }

    /// The sort that stands for `t`, a sort the proof declares or an
    /// application of a sort constructor it declares.
    fn sort_of(&mut self, t: Term) -> Result<CTerm> {
        if let Some(&s) = self.declared.get(&t) {
            return Ok(s);
        }
        self.next_sort += 1;
        let id = self.raw_nat(self.next_sort as usize)?;
        let s = self.named("$emb_USort", &[id])?;
        self.declared.insert(t, s);
        Ok(s)
    }

    /// The generated constructor of a symbol of the signature, looked up
    /// by name once per symbol.
    fn constructor(&mut self, st: &State, sym: Term) -> Result<Constructor> {
        if let Some(c) = self.constructors.get(sym) {
            return Ok(c);
        }
        let c = Self::constructor_by_name(st, sym)?;
        self.constructors.insert(sym, c);
        Ok(c)
    }

    /// [`Built::constructor`], by the symbol's name.
    fn constructor_by_name(st: &State, sym: Term) -> Result<Constructor> {
        let name = st.ck.store.symbol_name(sym).unwrap_or_default();
        let cname = match name {
            "eo::List" => "$eo_List".to_string(),
            "eo::List::nil" => "$eo_List_nil".to_string(),
            "eo::List::cons" => "$eo_List_cons".to_string(),
            _ => match st.ck.overloads_of(name).iter().position(|&o| o == sym) {
                // the n-th symbol of a name, as the compiler names it
                Some(i) if i > 0 => format!("$eoo_{name}.{}", i + 1),
                _ => name.to_string(),
            },
        };
        Constructor::from_name(&cname)
            .filter(|c| c.is_user() || cname.starts_with("$eo_List"))
            .ok_or_else(|| unsupported(format!("the checker for CPC has no symbol {name}")))
    }

    /// The symbol at the head of a curried application, and the first
    /// argument it is applied to. An application of a head to n arguments
    /// is n nested applications, and the conversion asks this of each of
    /// them: the answer is kept for every application passed on the way
    /// down, so that the n questions take n steps together, not n squared.
    fn head(&mut self, st: &State, t: Term) -> (Term, Option<Term>) {
        let store = &st.ck.store;
        let mut x = t;
        let mut first = None;
        let found = loop {
            if let Some(known) = self.heads.get(x) {
                break known;
            }
            if store.kind(x) != Kind::APPLY {
                break (x, first);
            }
            first = store.children(x).get(1).copied();
            x = store.child(x, 0);
        };
        // the applications passed on the way down to `x`
        let mut y = t;
        while y != x {
            self.heads.insert(y, found);
            y = store.child(y, 0);
        }
        found
    }

    fn is_signature_symbol(&self, st: &State, t: Term) -> bool {
        matches!(st.ck.store.kind(t), Kind::Symbol(SymbolKind::Const)) && t.id() < self.boundary
    }

    /// The arity of `t` if it is a sort constructor the proof declares: a
    /// constant whose type is `(-> Type ... Type Type)`, as `declare-sort`
    /// with a positive arity gives it. The front end nests function types,
    /// `(-> Type (-> Type Type))`, so the type is followed down to its
    /// result.
    fn sort_constructor_arity(&self, st: &State, t: Term) -> Option<usize> {
        let store = &st.ck.store;
        if !matches!(store.kind(t), Kind::Symbol(SymbolKind::Const))
            || t.id() < self.boundary
            || self.datatypes.contains_key(&t)
        {
            return None;
        }
        let mut ty = store.ty(t)?;
        let mut arity = 0;
        while store.kind(ty) == Kind::Node(NodeKind::FunctionType) {
            let &[arg, result] = store.children(ty) else {
                return None;
            };
            if store.kind(arg) != Kind::Type {
                return None;
            }
            arity += 1;
            ty = result;
        }
        (arity > 0 && store.kind(ty) == Kind::Type).then_some(arity)
    }

    fn is_sort_constructor(&self, st: &State, t: Term) -> bool {
        self.sort_constructor_arity(st, t).is_some()
    }

    /// Whether `t` is a sort constructor the proof declares applied to as
    /// many arguments as it takes. logos gives each such application a sort
    /// of its own (`normalizeSort`); one applied to fewer is no sort.
    fn is_sort(&self, st: &State, t: Term, head: Term) -> bool {
        let Some(arity) = self.sort_constructor_arity(st, head) else {
            return false;
        };
        // the arguments are counted down the curried application, which
        // for a sort is `arity` applications deep
        let store = &st.ck.store;
        let mut x = t;
        let mut args = 0;
        while store.kind(x) == Kind::APPLY && args <= arity {
            let Some(&f) = store.children(x).first() else {
                return false;
            };
            args += 1;
            x = f;
        }
        x == head && args == arity
    }

    fn shape(&mut self, st: &State, t: Term) -> Result<Shape> {
        let store = &st.ck.store;
        let children = store.children(t);
        Ok(match store.kind(t) {
            Kind::Node(NodeKind::Apply | NodeKind::ApplyOpaque) => {
                let f = children[0];
                if store.kind(t) == Kind::APPLY {
                    let head = self.head(st, t).0;
                    if self.is_sort(st, t, head) {
                        // an application of a sort constructor is a sort of
                        // its own
                        return Ok(Shape::Leaf);
                    }
                }
                if self.is_signature_symbol(st, f) {
                    let c = self.constructor(st, f)?;
                    let n = c.arity();
                    if n > 0 {
                        if children.len() - 1 < n {
                            return Err(unsupported(format!(
                                "{} takes {n} indices, in {}",
                                st.ck.show(f),
                                st.ck.show(t)
                            )));
                        }
                        return Ok(Shape::Indexed(c, n));
                    }
                }
                if store.kind(t) != Kind::APPLY {
                    return Err(unsupported(format!(
                        "an application with opaque arguments that the checker for CPC has no \
                         operator for: {}",
                        st.ck.show(t)
                    )));
                }
                Shape::Apply
            }
            Kind::Node(NodeKind::AsReturn) => {
                // (as f T); a step's arguments are not typed, so (as) and
                // (as f) get here too
                if let &[f, _ty] = children
                    && self.is_signature_symbol(st, f)
                {
                    let c = self.constructor(st, f)?;
                    if c.arity() == 1 {
                        return Ok(Shape::Indexed(c, 1));
                    }
                }
                return Err(unsupported(format!(
                    "a type annotation the checker for CPC has no operator for: {}",
                    st.ck.show(t)
                )));
            }
            Kind::Node(NodeKind::FunctionType) => Shape::Fun,
            Kind::Node(NodeKind::Variable) if children.len() == 2 => Shape::Var,
            Kind::Symbol(SymbolKind::Const)
                if t.id() >= self.boundary
                    && !self.datatypes.contains_key(&t)
                    && !self.refused_symbols.contains_key(&t) =>
            {
                match store.ty(t) {
                    Some(ty) if store.kind(ty) == Kind::Type => Shape::Leaf,
                    Some(_) if self.is_sort_constructor(st, t) => {
                        return Err(unsupported(format!(
                            "the sort constructor {} without its arguments",
                            st.ck.show(t)
                        )));
                    }
                    Some(ty) => Shape::UConst(ty),
                    None => {
                        return Err(unsupported(format!("{} has no type", st.ck.show(t))));
                    }
                }
            }
            Kind::Symbol(SymbolKind::Const) | Kind::Lit(_) | Kind::Type | Kind::BoolType => {
                Shape::Leaf
            }
            _ => {
                return Err(unsupported(format!(
                    "a term the checker for CPC has no form for: {}",
                    st.ck.show(t)
                )));
            }
        })
    }

    fn leaf(&mut self, st: &State, t: Term) -> Result<CTerm> {
        let store = &st.ck.store;
        match store.kind(t) {
            Kind::Type => self.named("$emb_Type", &[]),
            Kind::BoolType => self.named("$emb_Bool", &[]),
            Kind::Lit(_) => {
                let lit = match store.lit(t) {
                    Some(Lit::Bool(b)) => return self.store.boolean(*b).map_err(refused),
                    Some(Lit::Numeral(n)) => cc::Lit::Numeral(integer(n)?),
                    // logos has rationals only
                    Some(Lit::Decimal(q) | Lit::Rational(q)) => {
                        let text = q.to_string();
                        short_enough(&text)?;
                        cc::Lit::Rational(
                            cc::Rational::parse(&text)
                                .ok_or_else(|| unsupported(format!("the rational {q}")))?,
                        )
                    }
                    // and bit-vectors in binary only
                    Some(Lit::Hex(b) | Lit::Binary(b)) => {
                        if u64::from(b.size()) > Limits::default().bits {
                            return Err(refused(cc::CheckError::Limit));
                        }
                        cc::Lit::Binary(cc::BitVec::new(b.size(), &integer(b.value())?))
                    }
                    Some(Lit::String(s)) => {
                        cc::Lit::Str(cc::EoString::from_code_points(s.code_points().to_vec()))
                    }
                    None => return Err(unsupported("a literal without a value")),
                };
                self.store.literal(lit).map_err(refused)
            }
            Kind::Symbol(SymbolKind::Const) if t.id() < self.boundary => {
                let c = self.constructor(st, t)?;
                if c.arity() != 0 {
                    return Err(unsupported(format!(
                        "{} without its indices",
                        st.ck.show(t)
                    )));
                }
                self.store.construct(c, &[]).map_err(refused)
            }
            Kind::Symbol(SymbolKind::Const) => {
                if let Some(&d) = self.datatypes.get(&t) {
                    return Ok(d);
                }
                if let Some(why) = self.refused_symbols.get(&t) {
                    return Err(unsupported(format!("{}: {why}", st.ck.show(t))));
                }
                // a sort the proof declares
                self.sort_of(t)
            }
            // an application of a sort constructor
            _ => self.sort_of(t),
        }
    }

    /// The store's term for `root`. `memo` holds the terms converted
    /// before, and takes the new ones.
    fn convert_with(&mut self, st: &mut State, root: Term, memo: &mut impl Memo) -> Result<CTerm> {
        // Terms can be deep, so no recursion: each term is visited once to
        // find its shape and ask for its parts, and once more, with the
        // shape found, to be built from them.
        let mut todo: Vec<(Term, Option<Shape>)> = vec![(root, None)];
        while let Some((t, found)) = todo.pop() {
            if memo.contains(t) {
                continue;
            }
            let shape = match found {
                Some(shape) => shape,
                None => {
                    let shape = match self.parametric(st, t)? {
                        Some(shape) => shape,
                        None => self.shape(st, t)?,
                    };
                    let parts = Self::parts(st, t, &shape);
                    if !parts.is_empty() {
                        let at = todo.len();
                        todo.extend(
                            parts
                                .iter()
                                .filter(|&&p| !memo.contains(p))
                                .map(|&p| (p, None)),
                        );
                        if todo.len() > at {
                            todo.insert(at, (t, Some(shape)));
                            continue;
                        }
                    }
                    shape
                }
            };
            let get = |p: &Term| memo.get(*p).ok_or_else(|| unsupported("a cyclic term"));
            let children = st.ck.store.children(t);
            let built = match shape {
                Shape::Leaf => self.leaf(st, t)?,
                Shape::Done(c) => c,
                Shape::Headed(head, ts) => {
                    let mut acc = head;
                    for a in &ts {
                        acc = self.store.apply(acc, get(a)?).map_err(refused)?;
                    }
                    acc
                }
                Shape::IndexedDone(c, index, rest) => {
                    let mut acc = self.store.construct(c, &[index]).map_err(refused)?;
                    for a in &rest {
                        acc = self.store.apply(acc, get(a)?).map_err(refused)?;
                    }
                    acc
                }
                Shape::Apply => {
                    let mut acc = get(&children[0])?;
                    for a in &children[1..] {
                        acc = self.store.apply(acc, get(a)?).map_err(refused)?;
                    }
                    acc
                }
                Shape::Fun => {
                    let fun = self.named("$emb_FunType", &[])?;
                    let (ret, args) = children.split_last().ok_or_else(|| unsupported("a type"))?;
                    let mut acc = get(ret)?;
                    for a in args.iter().rev() {
                        let partial = self.store.apply(fun, get(a)?).map_err(refused)?;
                        acc = self.store.apply(partial, acc).map_err(refused)?;
                    }
                    acc
                }
                Shape::Indexed(c, n) => {
                    let fields = children[1..=n]
                        .iter()
                        .map(get)
                        .collect::<Result<Vec<_>>>()?;
                    let mut acc = self.store.construct(c, &fields).map_err(refused)?;
                    for a in &children[n + 1..] {
                        acc = self.store.apply(acc, get(a)?).map_err(refused)?;
                    }
                    acc
                }
                Shape::Var => {
                    let fields = [get(&children[0])?, get(&children[1])?];
                    self.named("$emb_Var", &fields)?
                }
                Shape::UConst(ty) => match self.declared.get(&t) {
                    Some(&c) => c,
                    None => {
                        self.next_const += 1;
                        let id = self.raw_nat(self.next_const as usize)?;
                        let ty = get(&ty)?;
                        let c = self.named("$emb_UConst", &[id, ty])?;
                        self.declared.insert(t, c);
                        c
                    }
                },
            };
            memo.insert(t, built);
        }
        memo.get(root).ok_or_else(|| unsupported("a cyclic term"))
    }

    /// The terms a term of the shape `shape` is built from, in the order
    /// they are converted in.
    fn parts<'a>(st: &'a State, t: Term, shape: &'a Shape) -> &'a [Term] {
        match shape {
            Shape::Leaf | Shape::Done(_) => &[],
            Shape::Headed(_, ts) | Shape::IndexedDone(_, _, ts) => ts,
            Shape::Apply | Shape::Fun | Shape::Var => st.ck.store.children(t),
            // the indices, then the rest
            Shape::Indexed(..) => &st.ck.store.children(t)[1..],
            Shape::UConst(ty) => std::slice::from_ref(ty),
        }
    }

    fn convert(&mut self, st: &mut State, t: Term) -> Result<CTerm> {
        let mut memo = std::mem::replace(&mut self.memo, ByHandle::new());
        let r = self.convert_with(st, t, &mut memo);
        self.memo = memo;
        r
    }

    fn list(&mut self, nil: &str, cons: &str, items: &[CTerm]) -> Result<CTerm> {
        let mut acc = self.named(nil, &[])?;
        for &item in items.iter().rev() {
            acc = self.named(cons, &[item, acc])?;
        }
        Ok(acc)
    }

    fn push(&mut self, formula: Term) {
        self.positions
            .entry(formula)
            .or_default()
            .push(self.stack.len());
        self.stack.push(formula);
    }

    fn truncate(&mut self, height: usize) {
        while self.stack.len() > height {
            if let Some(f) = self.stack.pop()
                && let Some(ps) = self.positions.get_mut(&f)
            {
                ps.pop();
            }
        }
    }

    /// What a step leaves in the state: a `step-pop` first takes away
    /// everything from its `assume-push` on.
    fn proved(&mut self, formula: Term, is_pop: bool) -> Result<()> {
        if is_pop {
            let height = self
                .push_heights
                .pop()
                .ok_or_else(|| unsupported("a step-pop without an assume-push"))?;
            self.truncate(height);
        }
        self.push(formula);
        Ok(())
    }

    fn assume(&mut self, st: &mut State, name: &str, formula: Term, is_push: bool) -> Result<()> {
        let f = self.convert(st, formula)?;
        if is_push {
            let cmd = self.named("$emb_cmd.assume_push", &[f])?;
            self.commands.push(cmd);
            self.labels.push(format!("the assume-push {name}"));
            self.push_heights.push(self.stack.len());
        } else {
            if !self.commands.is_empty() {
                // logos refuses this too: a proof is a set of assumptions
                // and the steps that refute it
                return Err(unsupported("an assume after the first proof step"));
            }
            self.assumptions.push(f);
        }
        self.push(formula);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn step(
        &mut self,
        st: &mut State,
        step_name: &str,
        rule: Term,
        proven: Option<Term>,
        premises: &[Term],
        args: &[Term],
        is_pop: bool,
    ) -> Result<()> {
        let rule_name = st
            .ck
            .store
            .symbol_name(rule)
            .unwrap_or_default()
            .to_string();
        let rule = match self.rules.get(&rule) {
            Some(&c) => c,
            None => {
                // the compiler writes the hyphens of a rule's name as
                // underscores
                let c = Constructor::from_name(&format!("$emb_r.{}", rule_name.replace('-', "_")))
                    .ok_or_else(|| {
                        unsupported(format!("the checker for CPC has no rule {rule_name}"))
                    })?;
                let c = self.store.construct(c, &[]).map_err(refused)?;
                self.rules.insert(rule, c);
                c
            }
        };
        let mut cargs = Vec::with_capacity(args.len());
        for &a in args {
            cargs.push(self.convert(st, a)?);
        }
        let cargs = self.list("$emb_al.nil", "$emb_al.cons", &cargs)?;
        let mut indices = Vec::with_capacity(premises.len());
        for &p in premises {
            // a premise is the proof of a formula; the checker wants to
            // know how far down its state the formula stands
            if st.ck.store.kind(p) != Kind::Node(NodeKind::Proof) {
                return Err(unsupported(format!(
                    "the premise {} is not a proof",
                    st.ck.show(p)
                )));
            }
            let formula = st.ck.store.child(p, 0);
            let pos = self
                .positions
                .get(&formula)
                .and_then(|ps| ps.last())
                .ok_or_else(|| {
                    unsupported(format!(
                        "a premise proving {} is not in scope",
                        st.ck.show(formula)
                    ))
                })?;
            indices.push(self.raw_nat(self.stack.len() - pos - 1)?);
        }
        let indices = self.list("$emb_indl.nil", "$emb_indl.cons", &indices)?;
        let name = if is_pop {
            "$emb_cmd.step_pop"
        } else {
            "$emb_cmd.step"
        };
        let cmd = self.named(name, &[rule, cargs, indices])?;
        self.commands.push(cmd);
        self.labels
            .push(format!("the step {step_name} (rule {rule_name})"));
        match proven {
            Some(formula) => {
                // the checker compares what the rule gives with what the
                // step states
                let f = self.convert(st, formula)?;
                let cmd = self.named("$emb_cmd.check_proven", &[f])?;
                self.commands.push(cmd);
                self.labels.push(format!(
                    "the conclusion of the step {step_name} (rule {rule_name}): the rule gives \
                     another formula"
                ));
                self.proved(formula, is_pop)
            }
            None => {
                self.pending_step = Some(is_pop);
                Ok(())
            }
        }
    }

    fn declare_datatypes(
        &mut self,
        st: &mut State,
        datatypes: &[(Term, Vec<Term>)],
        constructors: &[(Term, Vec<Term>)],
    ) -> Result<()> {
        let store = &st.ck.store;
        let sels_of = |c: Term| {
            constructors
                .iter()
                .find(|(c2, _)| *c2 == c)
                .map_or(&[][..], |(_, s)| s.as_slice())
        };
        let is_parametric = datatypes
            .iter()
            .any(|(d, _)| store.ty(*d).is_none_or(|ty| store.kind(ty) != Kind::Type));
        if is_parametric {
            // A parametric block is a template: its datatypes are declared
            // to the checker one instance at a time, as they are used.
            self.next_block += 1;
            for (d, conses) in datatypes {
                let mut params = Vec::new();
                let mut with_sels = Vec::new();
                for (k, &c) in conses.iter().enumerate() {
                    self.roles.insert(c, Role::Constructor(k));
                    for (j, &sel) in sels_of(c).iter().enumerate() {
                        self.roles.insert(sel, Role::Selector(k, j));
                        // a selector takes the datatype applied to its
                        // parameters
                        if let Some(&applied) =
                            store.ty(sel).and_then(|ty| store.children(ty).first())
                        {
                            params = spine(st, applied).1;
                        }
                    }
                    with_sels.push((c, sels_of(c).to_vec()));
                }
                self.templates.insert(
                    *d,
                    Template {
                        block: self.next_block,
                        name: store.symbol_name(*d).unwrap_or_default().to_string(),
                        params,
                        constructors: with_sels,
                    },
                );
            }
            return Ok(());
        }
        // the selectors of each constructor of each datatype, and the type
        // of each field: what the selector returns
        let mut shapes: Vec<Vec<Vec<(Term, Term)>>> = Vec::new();
        for (_, conses) in datatypes {
            let mut dshape = Vec::new();
            for &c in conses {
                let mut fields = Vec::new();
                for &sel in sels_of(c) {
                    fields.push((sel, field_type(st, sel)?));
                }
                dshape.push(fields);
            }
            shapes.push(dshape);
        }
        let dt_names: Vec<String> = datatypes
            .iter()
            .map(|(d, _)| store.symbol_name(*d).unwrap_or_default().to_string())
            .collect();
        // Inside the block, its datatypes are references by name.
        let mut memo = HashMap::default();
        let mut names = Vec::with_capacity(datatypes.len());
        for ((d, _), name) in datatypes.iter().zip(&dt_names) {
            let name = self.raw_name(name)?;
            let r = self.named("$emb_DatatypeTypeRef", &[name])?;
            memo.insert(*d, r);
            names.push(name);
        }
        // The datatypes of the block each constructor refers to, for the
        // order below.
        let block: Vec<Term> = datatypes.iter().map(|(d, _)| *d).collect();
        let mut refs: Vec<Vec<Vec<usize>>> = Vec::new();
        let mut bodies = Vec::with_capacity(datatypes.len());
        for dshape in &shapes {
            let mut drefs = Vec::new();
            let mut cons_terms = Vec::new();
            for fields in dshape {
                let mut crefs = Vec::new();
                let mut field_terms = Vec::new();
                for &(_, ty) in fields {
                    mentions(st, ty, &block, &mut crefs);
                    field_terms.push(self.convert_with(st, ty, &mut memo)?);
                }
                drefs.push(crefs);
                cons_terms.push(self.list("$emb_edtc.unit", "$emb_edtc.cons", &field_terms)?);
            }
            refs.push(drefs);
            bodies.push(self.list("$emb_edt.null", "$emb_edt.sum", &cons_terms)?);
        }
        // logos declares a block in an order in which each datatype has a
        // value built from the ones after it.
        let order = productive_order(&refs);
        let mut decl = self.named("$emb_edd.nil", &[])?;
        for &i in order.iter().rev() {
            decl = self.named("$emb_edd.cons", &[names[i], bodies[i], decl])?;
        }
        for (i, (d, conses)) in datatypes.iter().enumerate() {
            let arities: Vec<usize> = shapes[i].iter().map(Vec::len).collect();
            let inst = self.declared_terms(names[i], decl, &arities)?;
            self.datatypes.insert(*d, inst.sort);
            for (k, &c) in conses.iter().enumerate() {
                self.datatypes.insert(c, inst.constructors[k]);
                for (j, &(sel, _)) in shapes[i][k].iter().enumerate() {
                    self.datatypes.insert(sel, inst.selectors[k][j]);
                }
            }
        }
        Ok(())
    }

    /// The sort, the constructors and the selectors of the datatype `name`
    /// of the declaration `decl`, whose constructors take `arities`
    /// fields.
    fn declared_terms(&mut self, name: CTerm, decl: CTerm, arities: &[usize]) -> Result<Instance> {
        let sort = self.named("$emb_DatatypeType", &[name, decl])?;
        let mut constructors = Vec::new();
        let mut selectors = Vec::new();
        for (k, &n) in arities.iter().enumerate() {
            let ki = self.raw_nat(k)?;
            constructors.push(self.named("$emb_DtCons", &[name, decl, ki])?);
            let mut sels = Vec::new();
            for j in 0..n {
                let ji = self.raw_nat(j)?;
                sels.push(self.named("$emb_DtSel", &[name, decl, ki, ji])?);
            }
            selectors.push(sels);
        }
        Ok(Instance {
            sort,
            constructors,
            selectors,
        })
    }

    /// The parametric datatype and the arguments that the type `ty` applies
    /// it to, if `ty` is such an application.
    fn instance_key(&self, st: &State, ty: Term) -> Option<InstanceKey> {
        if self.templates.is_empty() {
            return None;
        }
        let (head, args) = spine(st, ty);
        let tmpl = self.templates.get(&head)?;
        // a datatype without fields has no parameters on record
        let fields = tmpl.constructors.iter().any(|(_, sels)| !sels.is_empty());
        (!fields || tmpl.params.len() == args.len()).then_some((head, args))
    }

    /// The field types of the instance `key`, constructor by constructor:
    /// those of the template with the arguments in place of the parameters.
    fn instance_fields(&self, st: &mut State, key: &InstanceKey) -> Result<Vec<Vec<Term>>> {
        let tmpl = &self.templates[&key.0];
        let ctx: pathos_check::Ctx = tmpl
            .params
            .iter()
            .copied()
            .zip(key.1.iter().copied())
            .collect();
        let mut out = Vec::new();
        for (_, sels) in &tmpl.constructors {
            let mut fields = Vec::new();
            for &sel in sels {
                let ty = field_type(st, sel)?;
                fields.push(if ctx.is_empty() {
                    ty
                } else {
                    st.ck.evaluate(ty, &ctx)
                });
            }
            out.push(fields);
        }
        Ok(out)
    }

    /// The instances of the block `block` that the type `ty` mentions.
    fn mentioned_instances(
        &self,
        st: &State,
        ty: Term,
        block: usize,
        found: &mut Vec<InstanceKey>,
    ) {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![ty];
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Some(key) = self.instance_key(st, t) {
                // its arguments may mention others
                todo.extend_from_slice(&key.1);
                if self.templates[&key.0].block == block && !found.contains(&key) {
                    found.push(key);
                }
                continue;
            }
            todo.extend_from_slice(st.ck.store.children(t));
        }
    }

    /// Declares the instance `root` to the checker, with the instances its
    /// fields need. As logos does it: the instances that need each other
    /// form one declaration, a declaration comes after those it refers to,
    /// and each instance is named `.par_<n>_<datatype>` in the order the
    /// instances are found.
    fn ensure_instance(&mut self, st: &mut State, root: &InstanceKey) -> Result<()> {
        if self.instances.contains_key(root) {
            return Ok(());
        }
        let block = self.templates[&root.0].block;
        // the instances not declared yet that `root` reaches, with their
        // fields and the instances each one mentions
        let mut nodes: Vec<InstanceKey> = vec![root.clone()];
        let mut fields: Vec<Vec<Vec<Term>>> = Vec::new();
        let mut uses: Vec<Vec<InstanceKey>> = Vec::new();
        let mut i = 0;
        while i < nodes.len() {
            let f = self.instance_fields(st, &nodes[i])?;
            let mut mentioned = Vec::new();
            for &ty in f.iter().flatten() {
                self.mentioned_instances(st, ty, block, &mut mentioned);
            }
            for key in &mentioned {
                if !self.instances.contains_key(key) && !nodes.contains(key) {
                    if nodes.len() >= 10_000 {
                        return Err(unsupported(
                            "a parametric datatype that needs too many instances",
                        ));
                    }
                    nodes.push(key.clone());
                }
            }
            fields.push(f);
            uses.push(mentioned);
            i += 1;
        }
        let n = nodes.len();
        let index = |key: &InstanceKey| nodes.iter().position(|k| k == key);
        // which instance reaches which
        let mut reach = vec![vec![false; n]; n];
        for (a, row) in reach.iter_mut().enumerate() {
            let mut todo = vec![a];
            while let Some(x) = todo.pop() {
                for b in uses[x].iter().filter_map(index) {
                    if !row[b] {
                        row[b] = true;
                        todo.push(b);
                    }
                }
            }
        }
        let mut names: Vec<Option<CTerm>> = vec![None; n];
        let mut done = vec![false; n];
        while done.iter().any(|d| !d) {
            // a group of instances that need each other and nothing else
            // that is not declared
            let Some(first) = (0..n).find(|&a| {
                !done[a] && (0..n).all(|b| done[b] || !reach[a][b] || reach[b][a] || a == b)
            }) else {
                return Err(unsupported(
                    "a parametric datatype whose instances have no order",
                ));
            };
            let group: Vec<usize> = (0..n)
                .filter(|&b| !done[b] && (b == first || (reach[first][b] && reach[b][first])))
                .collect();
            for &m in &group {
                self.next_instance += 1;
                let name = format!(
                    ".par_{}_{}",
                    self.next_instance, self.templates[&nodes[m].0].name
                );
                let name = self.raw_string(&name)?;
                names[m] = Some(name);
                let r = self.named("$emb_DatatypeTypeRef", &[name])?;
                self.building.insert(nodes[m].clone(), r);
            }
            // inside the declaration the group's instances are references,
            // so the terms built here are not those of the proof
            let mut memo = HashMap::default();
            let mut bodies = Vec::new();
            let mut refs: Vec<Vec<Vec<usize>>> = Vec::new();
            let mut failed = None;
            'group: for &m in &group {
                let mut cons_terms = Vec::new();
                let mut drefs = Vec::new();
                for cons_fields in &fields[m] {
                    let mut field_terms = Vec::new();
                    let mut mentioned = Vec::new();
                    for &ty in cons_fields {
                        self.mentioned_instances(st, ty, block, &mut mentioned);
                        match self.convert_with(st, ty, &mut memo) {
                            Ok(t) => field_terms.push(t),
                            Err(e) => {
                                failed = Some(e);
                                break 'group;
                            }
                        }
                    }
                    drefs.push(
                        mentioned
                            .iter()
                            .filter_map(|k| {
                                index(k).and_then(|x| group.iter().position(|&g| g == x))
                            })
                            .collect(),
                    );
                    cons_terms.push(self.list("$emb_edtc.unit", "$emb_edtc.cons", &field_terms)?);
                }
                refs.push(drefs);
                bodies.push(self.list("$emb_edt.null", "$emb_edt.sum", &cons_terms)?);
            }
            for &m in &group {
                self.building.remove(&nodes[m]);
            }
            if let Some(e) = failed {
                return Err(e);
            }
            let order = productive_order(&refs);
            let mut decl = self.named("$emb_edd.nil", &[])?;
            for &g in order.iter().rev() {
                let name =
                    names[group[g]].ok_or_else(|| unsupported("an instance without a name"))?;
                decl = self.named("$emb_edd.cons", &[name, bodies[g], decl])?;
            }
            for &m in &group {
                let arities: Vec<usize> = fields[m].iter().map(Vec::len).collect();
                let name = names[m].ok_or_else(|| unsupported("an instance without a name"))?;
                let inst = self.declared_terms(name, decl, &arities)?;
                self.instances.insert(nodes[m].clone(), inst);
                done[m] = true;
            }
        }
        Ok(())
    }

    /// The instance that the type `ty` is, declared if it was not.
    fn instance_of_type(&mut self, st: &mut State, ty: Term, what: Term) -> Result<InstanceKey> {
        let Some(key) = self.instance_key(st, ty) else {
            return Err(unsupported(format!(
                "{} is used at the type {}, which is not an instance of its datatype",
                st.ck.show(what),
                st.ck.show(ty)
            )));
        };
        self.ensure_instance(st, &key)?;
        Ok(key)
    }

    /// The constructor or selector `what`, which has the role `role` in its
    /// own datatype, in the instance `key` that the type `ty` is. An error
    /// if that is an instance of another datatype: the types do not say
    /// so for a tester or an updater, nor for an argument of a step, which
    /// is not typed.
    fn member(
        &self,
        st: &State,
        key: &InstanceKey,
        role: Role,
        what: Term,
        ty: Term,
    ) -> Result<CTerm> {
        let own = self.templates.get(&key.0).and_then(|tmpl| match role {
            Role::Constructor(k) => tmpl.constructors.get(k).map(|(c, _)| *c),
            Role::Selector(k, j) => tmpl
                .constructors
                .get(k)
                .and_then(|(_, sels)| sels.get(j))
                .copied(),
        });
        let found = (own == Some(what))
            .then(|| self.instances.get(key))
            .flatten()
            .and_then(|inst| match role {
                Role::Constructor(k) => inst.constructors.get(k).copied(),
                Role::Selector(k, j) => inst.selectors.get(k).and_then(|s| s.get(j)).copied(),
            });
        found.ok_or_else(|| {
            unsupported(format!(
                "{} is used at the type {}, which is not an instance of its datatype",
                st.ck.show(what),
                st.ck.show(ty)
            ))
        })
    }

    fn type_of(st: &mut State, t: Term) -> Result<Term> {
        st.ck
            .get_type(t, None)
            .ok_or_else(|| unsupported(format!("{} has no type", st.ck.show(t))))
    }

    /// What `t` is if it is a use of a parametric datatype: the sort of an
    /// instance, or one of its constructors, selectors, testers or
    /// updaters applied. Which instance follows from the types, as in
    /// logos: a constructor's from the type of its application, a
    /// selector's, a tester's and an updater's from the type of the term
    /// they are applied to.
    fn parametric(&mut self, st: &mut State, t: Term) -> Result<Option<Shape>> {
        if self.templates.is_empty() {
            return Ok(None);
        }
        // Only an application of one of these can be such a use: a
        // parametric datatype, one of its constructors or selectors, an
        // annotated constructor or an indexed operator (both opaque
        // applications), or an operator whose first argument is a
        // constructor or selector, as in (is cons x). Anything else is
        // told from its head, without going through its arguments.
        let (head, first) = self.head(st, t);
        if !self.templates.contains_key(&head)
            && !self.roles.contains_key(&head)
            && st.ck.store.kind(head) != Kind::Node(NodeKind::ApplyOpaque)
            && !first.is_some_and(|a| self.roles.contains_key(&a))
        {
            return Ok(None);
        }
        if let Some(key) = self.instance_key(st, t) {
            if let Some(&r) = self.building.get(&key) {
                return Ok(Some(Shape::Done(r)));
            }
            self.ensure_instance(st, &key)?;
            return Ok(Some(Shape::Done(self.instances[&key].sort)));
        }
        let (head, args) = spine(st, t);
        // a constructor that needs its type comes with it: (as nil (List Int))
        let annotated = (st.ck.store.kind(head) == Kind::Node(NodeKind::ApplyOpaque))
            .then(|| st.ck.store.children(head).to_vec())
            .filter(|c| {
                c.len() == 2 && matches!(self.roles.get(&c[0]), Some(Role::Constructor(_)))
            });
        if let Some(c) = annotated {
            let Some(&role) = self.roles.get(&c[0]) else {
                return Ok(None);
            };
            let key = self.instance_of_type(st, c[1], c[0])?;
            let cons = self.member(st, &key, role, c[0], c[1])?;
            return Ok(Some(Shape::Headed(cons, args)));
        }
        match self.roles.get(&head).copied() {
            Some(role @ Role::Constructor(_)) => {
                let ty = Self::type_of(st, t)?;
                let key = self.instance_of_type(st, ty, head)?;
                let cons = self.member(st, &key, role, head, ty)?;
                return Ok(Some(Shape::Headed(cons, args)));
            }
            Some(role @ Role::Selector(..)) => {
                let Some(&operand) = args.first() else {
                    return Err(unsupported(format!(
                        "the selector {} without the term it selects from",
                        st.ck.show(head)
                    )));
                };
                let ty = Self::type_of(st, operand)?;
                let key = self.instance_of_type(st, ty, head)?;
                let sel = self.member(st, &key, role, head, ty)?;
                return Ok(Some(Shape::Headed(sel, args)));
            }
            None => {}
        }
        // a tester or an updater, (_ is cons) or (update sel), applied
        let (op, indexed, rest) = if st.ck.store.kind(head) == Kind::Node(NodeKind::ApplyOpaque) {
            let c = st.ck.store.children(head);
            if c.len() != 2 {
                return Ok(None);
            }
            (c[0], c[1], args)
        } else if args.len() >= 2 {
            (head, args[0], args[1..].to_vec())
        } else {
            return Ok(None);
        };
        let Some(role) = self.roles.get(&indexed).copied() else {
            return Ok(None);
        };
        if !self.is_signature_symbol(st, op) {
            return Ok(None);
        }
        let c = self.constructor(st, op)?;
        let Some(&operand) = rest.first() else {
            return Err(unsupported(format!(
                "{} without the term it is applied to",
                st.ck.show(t)
            )));
        };
        if c.arity() != 1 {
            return Ok(None);
        }
        let ty = Self::type_of(st, operand)?;
        let key = self.instance_of_type(st, ty, indexed)?;
        let index = self.member(st, &key, role, indexed, ty)?;
        Ok(Some(Shape::IndexedDone(c, index, rest)))
    }

    /// The assumption list as the checker takes it. The checker pushes the
    /// head of the list last, so the list starts with the last assumption.
    fn assumption_list(&mut self) -> Result<CTerm> {
        let mut reversed = self.assumptions.clone();
        reversed.reverse();
        self.list("$emb_al.nil", "$emb_al.cons", &reversed)
    }

    /// Says where the compiled checker stops accepting the proof.
    pub fn explain(&mut self) -> Result<String> {
        let assumptions = self.assumption_list()?;
        let (store, commands, labels) = (&mut self.store, &self.commands, &self.labels);
        cc::with_checker_stack(|| crate::explain::explain(store, assumptions, commands, labels))
            .map_err(|e| Error::plain(format!("the compiled checker stopped: {e}")))
    }

    /// Sets how deep the checker's functions may nest. Call it before
    /// anything is converted: the store is made again.
    pub fn set_depth(&mut self, depth: u32) {
        let caching = self.caching;
        self.store = Store::new(Limits {
            terms: u32::MAX,
            calls: u64::MAX,
            depth,
            bits: Limits::default().bits,
        });
        self.store.set_caching(caching);
        self.depth = depth;
    }

    /// The checker's caches after a run, in one line.
    pub fn cache_stats(&self) -> String {
        let c = self.store.cache_stats();
        format!(
            "caches: types {} hits, {} misses, {} entries; programs {} hits, {} misses, {} entries",
            c.type_hits,
            c.type_misses,
            c.type_entries,
            c.program_hits,
            c.program_misses,
            c.program_entries
        )
    }

    /// Where the checker's time goes: the commands grouped by what they
    /// are (a rule's steps, the comparisons of conclusions), slowest first.
    pub fn profile(&mut self) -> Result<String> {
        let assumptions = self.assumption_list()?;
        let (store, commands) = (&mut self.store, &self.commands);
        let times =
            cc::with_checker_stack(|| crate::explain::time_commands(store, assumptions, commands))
                .map_err(|e| Error::plain(format!("the compiled checker stopped: {e}")))?;
        let mut by_kind: HashMap<&str, (f64, usize)> = HashMap::default();
        for (label, t) in self.labels.iter().zip(&times) {
            // "the step @p (rule r)" is of the kind "rule r"
            let kind = match label.find("(rule ") {
                Some(i) if label.starts_with("the step") => {
                    label[i + 1..].split(')').next().unwrap_or(label)
                }
                Some(_) => "comparing a conclusion",
                None => "assume-push",
            };
            let e = by_kind.entry(kind).or_default();
            e.0 += t;
            e.1 += 1;
        }
        let mut rows: Vec<_> = by_kind.into_iter().collect();
        rows.sort_by(|a, b| b.1.0.total_cmp(&a.1.0));
        let total: f64 = times.iter().sum();
        let mut out = format!("{} commands in {total:.3} s", times.len());
        for (kind, (t, n)) in rows.into_iter().take(12) {
            out.push_str(&format!("\n  {t:9.3} s  {n:7}  {kind}"));
        }
        Ok(out)
    }

    /// Runs the compiled checker on what was written down.
    pub fn check(&mut self) -> Result<Verdict> {
        let assumptions = self.assumption_list()?;
        let commands = self.commands.clone();
        let commands = self.list("$emb_cmdl.nil", "$emb_cmdl.cons", &commands)?;
        let depth = self.depth;
        self.store.check_proof(assumptions, commands).map_err(|e| {
            // Terms and calls are not limited here (see `new`), so a limit is
            // the depth or a number too large to compute.
            let hint = if e == cc::CheckError::Limit {
                format!(
                    " (the checker's functions nested deeper than {depth}, \
                     which --depth=N raises, or a number was too large to compute)"
                )
            } else {
                String::new()
            };
            Error::plain(format!(
                "the compiled checker stopped without a verdict: {e}{hint}"
            ))
        })
    }
}

fn integer(n: &pathos_term::Integer) -> Result<cc::Integer> {
    let text = n.to_string_base(10);
    short_enough(&text)?;
    cc::Integer::parse(&text, 10).ok_or_else(|| unsupported(format!("the integer {n}")))
}

/// Refuses the text of a number that is surely past the checker's limit on
/// binary digits (`Limits::bits`): more decimal digits than that. Parsing
/// it would recurse once per 32 bits, on this thread. A shorter number past
/// the limit is refused by the store.
fn short_enough(text: &str) -> Result<()> {
    if text.len() as u64 > Limits::default().bits {
        return Err(refused(cc::CheckError::Limit));
    }
    Ok(())
}

/// The type of the field a selector selects: what the selector returns.
fn field_type(st: &State, sel: Term) -> Result<Term> {
    let store = &st.ck.store;
    store
        .ty(sel)
        .and_then(|ty| store.children(ty).last().copied())
        .ok_or_else(|| unsupported("a selector without a type"))
}

/// The head of a curried application and its arguments, in order.
fn spine(st: &State, mut t: Term) -> (Term, Vec<Term>) {
    let mut args = Vec::new();
    while st.ck.store.kind(t) == Kind::APPLY {
        let children = st.ck.store.children(t);
        args.extend(children[1..].iter().rev());
        t = children[0];
    }
    args.reverse();
    (t, args)
}

/// Adds to `found` the positions in `block` of the terms `t` mentions.
fn mentions(st: &State, t: Term, block: &[Term], found: &mut Vec<usize>) {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Some(i) = block.iter().position(|&b| b == t) {
            if !found.contains(&i) {
                found.push(i);
            }
            continue;
        }
        todo.extend_from_slice(st.ck.store.children(t));
    }
}

/// logos's `productiveOrder` (`Logos/Parser/Core.lean`): the positions of
/// the datatypes of a block in the order it is declared in. `refs` gives,
/// for each datatype and each of its constructors, the datatypes of the
/// block the constructor refers to. A datatype is ready once one of its
/// constructors refers only to datatypes placed before; those ready first
/// come last.
fn productive_order(refs: &[Vec<Vec<usize>>]) -> Vec<usize> {
    let mut placed: Vec<usize> = Vec::new();
    let mut remaining: Vec<usize> = (0..refs.len()).collect();
    let mut order: Vec<usize> = Vec::new();
    for _ in 0..refs.len() {
        let (ready, rest): (Vec<usize>, Vec<usize>) = remaining.iter().partition(|&&d| {
            refs[d]
                .iter()
                .any(|cons| cons.iter().all(|r| placed.contains(r)))
        });
        if ready.is_empty() {
            break;
        }
        placed.extend_from_slice(&ready);
        order.splice(0..0, ready);
        remaining = rest;
    }
    remaining.extend(order);
    remaining
}

/// The plugin: it shares what it builds with the caller, which runs the
/// checker when the proof has been read.
pub struct Adapter {
    built: Rc<RefCell<Built>>,
}

impl Adapter {
    /// An adapter for a state that holds the signature and nothing else
    /// yet.
    pub fn new(st: &State, caching: bool) -> (Adapter, Rc<RefCell<Built>>) {
        let boundary = u32::try_from(st.ck.store.len()).unwrap_or(u32::MAX);
        let built = Rc::new(RefCell::new(Built::new(boundary, caching)));
        (
            Adapter {
                built: built.clone(),
            },
            built,
        )
    }
}

impl Plugin for Adapter {
    fn bind(&mut self, st: &mut State, _name: &str, e: Term) -> Result<()> {
        let mut b = self.built.borrow_mut();
        // the conclusion of a step the interpreter checked
        if let Some(is_pop) = b.pending_step
            && st.ck.store.kind(e) == Kind::Node(NodeKind::Proof)
        {
            b.pending_step = None;
            let formula = st.ck.store.child(e, 0);
            b.proved(formula, is_pop)?;
        }
        Ok(())
    }

    fn declare_datatypes(
        &mut self,
        st: &mut State,
        datatypes: &[(Term, Vec<Term>)],
        constructors: &[(Term, Vec<Term>)],
    ) -> Result<()> {
        self.built
            .borrow_mut()
            .declare_datatypes(st, datatypes, constructors)
    }

    fn notify_assume(
        &mut self,
        st: &mut State,
        name: &str,
        proven: &mut Term,
        is_push: bool,
    ) -> Result<()> {
        self.built.borrow_mut().assume(st, name, *proven, is_push)
    }

    fn notify_step(
        &mut self,
        st: &mut State,
        name: &str,
        rule: Term,
        proven: Option<Term>,
        premises: &[Term],
        args: &[Term],
        is_pop: bool,
        err: Option<&mut String>,
    ) -> Result<Option<StepResult>> {
        if err.is_some() {
            // asked again, for the reason of a failure: the step is
            // already written down
            return Ok(None);
        }
        self.built
            .borrow_mut()
            .step(st, name, rule, proven, premises, args, is_pop)?;
        // With a stated conclusion the front end goes on as if the step
        // proved it; the compiled checker says later whether it does.
        // Without one, the interpreter computes what the step proves.
        Ok(proven.map(|p| StepResult { result: Some(p) }))
    }
}
