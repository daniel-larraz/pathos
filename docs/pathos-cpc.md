# How `pathos` checks a proof

`pathos` checks proofs in CPC, the calculus cvc5 writes. Its rules are
not interpreted: they are Rust code that Ethos's `rust-meta` stage
compiles from logos's CPC signature
([cvc5/ethos#274](https://github.com/cvc5/ethos/pull/274), merged into
Ethos's main branch). The compiled code mirrors, function by function, the
checker of [logos](https://github.com/cvc5/logos), whose Lean definitions
give CPC its meaning. Charon and Aeneas translate it to Lean
([aeneas.md](aeneas.md)), and pathos proves that Lean correct against
logos's definitions: if the compiled checker returns `Correct`, the
assumptions are unsatisfiable as logos defines it
([proofs.md](proofs.md), "The top-level theorem"; [trust.md](trust.md)
for what that covers and what is trusted). This file is about the
program: its parts, how a proof gets from its text to the compiled
checker, where it reads a proof differently from logos, and what it
costs.

The repository also builds `pathos-eo`, a checker for any Eunoia
signature that interprets the signature, as Ethos does. It shares
`pathos`'s front end and is compared with Ethos by the difftest harness,
but it is not part of the verified pipeline; the
[README](../README.md#pathos-eo-the-eunoia-interpreter) says what it is.

`pathos` takes one proof and, like logos, prints `correct` (exit status 0),
`incorrect` (1) or `incomplete` (2). A proof it cannot read is an error on
standard error, with status 1 and no verdict. `incomplete` means the proof
is a refutation, but of a problem outside the fragment logos's theorem
covers.

```
pathos [--explain] [--profile] [--no-cache] [--cache-stats] [--depth=N] <proof.cpc>
```

`--explain` says which command of an incorrect proof the checker does not
accept, `--profile` which rules its time goes to; `--no-cache` and
`--cache-stats` are for measuring the checker's caches; `--depth` sets
how deep the checker's functions may nest (the checker's own default,
262,144 on its 4 GiB stack, unless given; 16,384 before Ethos `60e3e86c`,
when the stack was 256 MiB). A proof that nests deeper stops with `Limit`, and
the message names the depth and `--depth`. `--version` says which numbers
the checker computes with.

### The checker on malachite's numbers

`cargo build --release --locked --features malachite` builds `pathos` with
the compiled checker computing on `malachite`'s integers and rationals
(`num_malachite.rs` of its crate, the runtime's numbers before Ethos
had its own) instead of its own (`num.rs`, which the proofs are about).
It is for comparing the two, in speed and in verdicts, on the same
code otherwise. The proofs hold for it too, with a larger trusted base:
they then assume that `malachite`'s numbers meet the specifications they
use of `num.rs`, as pathos did before it proved them (the axioms of
`proofs/PathosProofs/Trusted.lean` at pathos `3782c7f`). `pathos
--version` says which a binary is (`numbers: built-in, proved` or
`numbers: malachite, trusted`), and `scripts/package` keeps releases
on the smaller trusted base by refusing a build with the feature. CI
builds, lints and tests it too.

## The parts

| Part | Where | Verified? |
| --- | --- | --- |
| The compiled checker: rules, typing, the state of assumptions and steps, the final test | `generated/cpc-checker` (crate `pathos-compiled-checker`) | Yes. Charon and Aeneas translate all of it but `num.rs` (whose functions are specified by assumptions) and `front.rs`, and `check_proof_correct` is about that Lean ([proofs.md](proofs.md)) |
| The checker's thread, and what works on names and text | `generated/cpc-checker/src/front.rs`, with `names.rs` | No: not translated. `Store::check_proof` runs the proved `check_proof_inner` on a thread with a larger stack |
| The front end: lexer, parser, elaboration | `crates/pathos-syntax`, `-term`, `-check`, `-elab`, shared with `pathos-eo` | No, as logos's parser is outside logos's theorem; compared with Ethos ([ethos-differences.md](ethos-differences.md)) |
| The adapter: from the front end's terms and commands to the compiled checker's | `crates/pathos/src/adapter.rs` | No; compared with logos ("Comparing with logos", below) |

`generated/cpc-checker` is generated code and is never edited by hand.
`scripts/generate-cpc` writes it, from the commit of Ethos's main branch
that the script names and from logos's CPC at `LOGOS_REV`
(`install/defs/Cpc.cached.eo`); `generated/cpc-checker/GENERATED.md` records
both, and `scripts/generate-cpc --check` says whether the directory is what
those revisions generate. CI runs `scripts/generate-cpc --check --from-note`,
which regenerates the crate from the two commits `GENERATED.md` names (the
Ethos one looked for in cvc5/ethos, then in the harness's fork, where work
not yet merged upstream lives) and fails on any difference: every change to
the checker is a change to Ethos's generator or runtime, so it can go
upstream as it is. It is a Cargo workspace of its own, so pathos's
lints, formatting and tests do not apply to it; its dependencies are the
three `malachite` crates at the versions pathos pins.

## How a proof is checked

1. **CPC is built in.** `Cpc.cached.eo`, the signature the checker was
   compiled from, is in `generated/cpc-checker`. The build script of
   `crates/pathos` reads it once with the front end and stores the resulting
   state in the binary (`State::signature_image`), so a run starts from that
   state in about 3 ms. The proof's own `include` and `reference` commands
   are read and ignored, as in logos.
2. **The front end reads the proof** against that signature as `pathos-eo`
   would: it resolves names and overloads, expands `define` (and the
   `eo::define` of the signature's macros: a proof has no `let`, since
   cvc5/ethos#313, and no `eo::` symbol, since cvc5/ethos#315),
   desugars applications by the operators' attributes, computes nil
   terminators, and types every term. An ill-typed or malformed proof is an
   error here, with Ethos's message. Where Ethos's reading of a literal or
   a name is a bug, `pathos` reads as logos does instead: see "Where the
   front end of `pathos` differs from `pathos-eo`'s" below.
3. **The adapter writes the checker's input.** It is a plugin of the front
   end (`pathos_elab::Plugin`). For each `assume` it converts the formula
   and adds it to the assumption list. For each `assume-push`, `step` and
   `step-pop` it adds a command to the command list; the rule programs of
   the interpreter are run only for a step that states no conclusion, to
   compute it (see "Commands").
4. **`check_proof` runs once**, on the two lists, and gives the verdict.

### Terms

The front end's term, after its desugaring, is converted node by node,
without recursion (terms can be a million applications deep) and once per
distinct term.

| Front end | Compiled checker |
| --- | --- |
| A symbol of CPC | The constructor of that name (`Constructor::from_name`); the n-th symbol of a name is `$eoo_<name>.<n>`, as the compiler names it |
| `(f a b)`, curried | `Store::apply`, twice |
| An operator with indices, `(extract 3 1)`, `(_ is cons)`, `(as set.empty (Set Int))` | The constructor with its indices as fields |
| `true`, `5`, `3/2`, `"s"`, `#b01` | `boolean`, `numeral`, `literal`; decimals are rationals and hexadecimals are binary, as in logos |
| `Bool`, `Type`, `(-> A B)` | `$emb_Bool`, `$emb_Type`, `$emb_FunType` applied to `A` and `B` |
| A bound variable `(eo::var "x" T)` | `$emb_Var` |
| A constant the proof declares | `$emb_UConst` with a number and its type |
| A sort the proof declares, or a sort constructor it declares (`declare-sort` with an arity of 1 or more) applied to all its arguments: one for each distinct application, as in logos (`normalizeSort`) | `$emb_USort` with a number |
| A datatype, a constructor, a selector | `$emb_DatatypeType`, `$emb_DtCons`, `$emb_DtSel` with the declaration of the whole block |

Constants and sorts are numbered from 1 in the order they are first used.
A block of datatypes is declared in the order logos's parser puts it in
(`productiveOrder`): the checker's translation to SMT finds a value of a
datatype only through the datatypes declared after it. A parametric
datatype is declared one instance at a time: `(List Int)` becomes a
datatype of its own, named `.par_<n>_List`, with the instances its fields
need; instances that need each other form one declaration. Which instance a
constructor belongs to follows from the type of its application; for a
selector, a tester or an updater, from the type of the term it is applied
to.

### Commands

| Proof | Command list |
| --- | --- |
| `(assume @a F)` | none: `F` joins the assumptions |
| `(assume-push @a F)` | `assume_push F` |
| `(step @p F :rule r :premises (...) :args (...))` | `step r args indices`, then `check_proven F` |
| `(step-pop @p F :rule r ...)` | `step_pop r args indices`, then `check_proven F` |

A premise is given to the checker as its distance from the top of the
checker's state. The adapter keeps the formulas of that state as the proof
goes and finds a premise by the formula it proves, the most recent one; two
entries with the same formula are the same premise to the checker. A
premise that is no longer in the state (it was proved inside a scope that a
`step-pop` closed) is an error.

`check_proven` makes the checker compare what the rule gives with what the
step states. A step without a stated conclusion is checked by the compiled
checker all the same; to know which formula it leaves in the state, the
adapter lets the interpreter compute it. The interpreter only computes it:
the front end reads CPC's rules without their `:requires`
(`skip_requires`, below), and the compiled checker checks the rule,
requirements included, and compares what it gives with the formula the
interpreter computed. So a step whose requirements fail is `incorrect`, as
in logos, and not an error of the front end, as in Ethos and `pathos-eo`.

## Where the front end of `pathos` differs from `pathos-eo`'s

`pathos` reads with `Options::cpc_checker()`: Ethos's defaults, and four
options that are not Ethos's and that `pathos-eo` never sets
([daniel-larraz/pathos#1](https://github.com/daniel-larraz/pathos/issues/1)).
The first three read a term as logos does where Ethos's reading is a bug;
the fourth, `skip_requires`, leaves to the compiled checker a check the
front end would only repeat.

- **`keep_all_chars`: every character of a string literal, and of a bound
  variable's name, is kept, as UTF-8.** Ethos refuses a control character
  in a string literal, a tab, a line feed or a carriage return included
  (since cvc5/ethos#309; before, it dropped those three, so that
  `"a<tab>b"` was `"ab"`), and the bytes from 128 up; it keeps every byte
  of a quoted symbol in a bound variable's name (since #309; before, it
  dropped the same characters, so that `|a<tab>b|` and `ab` were one
  variable), each byte a code point of its own, so that `|é|` is named
  `"\u{c3}\u{a9}"`. logos reads its input as UTF-8 and keeps every character, as
  SMT-LIB 2.6 does: a raw tab is the code point 9, the same string as
  `"\u{9}"`, and `"é"` is `"\u{e9}"`. So does `pathos`: the lexer lets a
  string literal hold any byte up to its closing quote (a NUL included),
  the literal is decoded as UTF-8 (one that is not UTF-8 is an error, as it
  is for logos, which cannot read such a file at all), and `\u` escapes are
  decoded as before. A bound variable's name is the symbol as written,
  decoded as UTF-8, without escapes, as logos has it; Ethos reads it as a
  string literal.
- **`refuse_capture`: a `let` value or a macro argument that a binder
  would capture is refused**, with a parse error, as logos does since
  [cvc5/logos#552](https://github.com/cvc5/logos/pull/552). Bound
  variables are `(eo::var "x" T)`, one for each name and type, and `let`,
  `eo::define` and a `define` with parameters substitute without renaming,
  so in `(forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y))))` the
  inner binder would capture the outer `x` that `y` stands for, and the
  term would be `(forall ((x Int)) (forall ((x Int)) (= x x)))`. Ethos
  read it so until cvc5/ethos#313, and so did `pathos` and logos: they
  accepted a refutation of the two being equal, a proof of a false
  statement. SMT-LIB renames the inner variable; a checker cannot, since a
  step's conclusion has to match the assumptions as written, so `pathos`
  refuses the input instead.

  Since #313, `let` is read only in reference files, by Ethos and by both
  pathos binaries, and in a proof it is an unknown symbol (`Could not find
  symbol let. Note that let is not supported in proofs.`), as it is for
  logos since cvc5/logos#555 (`c88e4c2d`); cvc5 no longer writes it in
  CPC proofs (cvc5/cvc5#13278). The `pathos` binary ignores reference
  files, as logos does, so in what it reads the rule applies to `define`,
  and to `eo::define` in the signature's macros (since cvc5/ethos#315 a
  proof has no `eo::` symbols, for Ethos and both pathos binaries). In a
  reference file the front end follows Ethos (since `4387d4c6`) under both
  option sets: a binder, inside a `let`, of a
  variable free in the `let`'s term is an error whether or not the `let`
  is used under it, so `(assert (forall ((x Int)) (let ((y (P x))) (Q y
  (forall ((x Int)) (P x))))))` is refused, and that check comes before
  the one below would see a use. An application of a macro that a binder
  would capture is refused so:

  ```
  Error: t.cpc:2.42: Cannot apply f here: its argument 1 mentions the bound variable x, which a binder in the body of f rebinds, so x would be captured
  ```

  on standard error, with exit status 1 and no verdict, as for any other
  proof the front end cannot read. The tracking is lexical, as logos's
  (`crates/pathos-elab/src/capture.rs`). Each name a binder binds carries
  its variable, and each `let` name the bound variables its value mentions
  (those bound inside the value do not count), with the number of binders
  around the `let`; a use of the name under a newer binder that rebinds one
  of those variables is refused. A macro's body is a term by the time it is
  applied, so the binders around each parameter's occurrences are found on
  that term, once per macro, and an argument of a direct application that
  mentions a variable one of them rebinds is refused (`Cannot apply f here:
  its argument 1 mentions the bound variable x, ...`); the signature's
  macros are checked as the proof's are. Each limit errs on the side of
  refusing:

  - variables are compared by name, so an inner binder of the same name
    and another type is refused too;
  - a macro reached otherwise than by its name, as in `((as f Bool) a)`,
    is taken to have arguments that mention every variable in scope, and
    a binder of a macro's body whose variable list is a parameter is taken
    to capture any variable, and so is an application in the body whose
    head is not ground for a reason other than being a parameter (an
    `eo::ite` choosing between binders), since it may become a binder;
  - an application in a macro's body whose head is one of the macro's
    parameters, as `(h a)` or `(Q (@list (eo::var "x" Int)) a)`, is judged
    by the term the macro is applied to for that parameter: a constant
    with `:binder` or `:let-binder`, or an application of one such as
    `(forall L)`, binds the variables of its list (or of the application's
    first argument); a term that is not ground, or that cannot be classified
    (one that evaluates, say), may bind any; a declared or builtin
    constant, a literal or a variable, or an application of one, binds
    none; and a macro binds what its body binds around its parameter in
    that position, followed through macros given on in the same way (a
    macro at the head is not reduced by evaluation, so this only errs on
    the side of refusing). So `(m p x)` with `(define m ((h (-> Int Bool))
    (a Int)) (h a))` and a declared `p` is read as `(p x)`, while
    `(m forall …)` or a macro whose body binds `x` around its parameter is
    refused, with a message that names the parameter and the term given
    for it (`… its argument 1, forall, given for the parameter Q that the
    body of g applies, is or may become a binder of x …`);
  - where overloading may pick a shadowed binding of a name (the head of
    an application, or the symbol of an `as`), every binding counts.

  Nothing else changes: a value used only outside the inner binder, a
  value that mentions no bound variable, or a `let` never used under the
  inner binder is read exactly as before. A variable list given as a term,
  `(forall (@list v) F)` (with `v` a `let` name for `(@var "x" Int)`, or
  the `@var` itself), binds no name, as in logos, whose parser too binds
  names only for a sorted variable list: the variables in it are the terms
  written there, as cvc5 means them. The difference from cvc5's own parser
  (which, by default, renames a binder whose variable occurs in an
  enclosing `let` value, whether or not the `let` name is used beneath it,
  and warns) is as in logos's `docs/smt-lib-conformance.md`. The witnesses
  are in `crates/pathos/tests/witnesses` (`capture-*`, `let-proof` for
  `let` in a proof, and `eo-proof` for an `eo::` symbol in one), and the cases in
  `crates/pathos-elab/tests/capture.rs` (those of `let` read from a
  reference file).
- **`logos_commands`: a proof uses only the commands logos reads.** logos's
  parser reads `declare-const`, `declare-fun`, `declare-sort`,
  `declare-datatype`, `declare-datatypes`, `define`, `include`,
  `reference`, `assume`, `assume-push`, `step` and `step-pop`, and refuses
  anything else with `unrecognized command` (`parseCommand` in
  `Logos/Parser/Core.lean`); its `declare-const` and `define` take no
  attributes, since they match the exact shapes `(declare-const n T)` and
  `(define n (params) body)`. `pathos` refuses the same in a proof (not in
  the signature, which is read without this). `program`, `declare-rule`
  and `declare-parameterized-const` are commands only in signatures since
  cvc5/ethos#315, so in a proof the front end refuses them under both
  option sets, with Ethos's message:

  ```
  Error: t.cpc:1.2: The command program is only supported in signatures, which can be included in proofs via include
  ```

  `logos_commands` refuses the rest, `declare-consts`, `echo`, `exit`,
  `reset` and `set-option`, with

  ```
  Error: t.cpc:1.2: Cannot use declare-consts in a proof: pathos reads only the commands logos reads (declare-const, declare-sort, declare-datatype, declare-datatypes, define, include, reference, assume, assume-push, step and step-pop)
  ```

  and attributes on `declare-const` or `define` (`:binder`, `:type`, ...)
  with `Cannot use attributes on declare-const in a proof: ...`. A program
  substitutes its arguments without renaming as a macro does, a binder the
  proof declares could bind in ways `refuse_capture` does not follow, and
  none of these is in a proof cvc5 prints (none in the 1,251 proofs of the
  corpus). `declare-fun` and `set-info` are not commands of a Eunoia
  proof, for Ethos or `pathos`, outside reference files (see below).
- **`skip_requires`: CPC's rules are read without their `:requires`.**
  In Ethos a rule is a program whose result is its conclusion guarded by
  its requirements (`eo::requires`), so the front end of `pathos-eo`
  checks a step by evaluating both. In `pathos` the compiled checker
  checks every step, requirements included, and `check_proven` compares
  what it gives with the conclusion the front end has: the front end only
  needs the conclusion of a step that states none, to know which formula
  it leaves in the state (above). Evaluating the requirements too was the
  same work as all of `pathos-eo`'s, done before the compiled checker did
  it again: on a proof whose one `aci_norm` step has an `or` of about
  20,000 disjuncts, it was a quarter of the time (85 s, 63 s without it).
  Only the `:requires` attribute of `declare-rule` is left out (77 of
  CPC's 631 rules have one); an `eo::requires` in a rule's conclusion or
  in a program stays, so a `trans` step whose premises do not chain is
  still an error of the front end (its requirement is in `$mk_trans`;
  [proofs.md](proofs.md), "What Ethos does"). A step whose `:requires`
  fail is `incorrect`, as in logos, where `pathos` stopped with Ethos's
  `A step of rule aci_norm failed to check` and no verdict (witnesses
  `requires-*`); `--explain` names the step. A wrong step that states no
  conclusion, of a rule whose conclusion a program computes
  (`instantiate`, `skolemize`, `concat_*`, ...), costs one evaluation of
  that program before the compiled checker rejects it; should the program
  get stuck there, the step is an error of the front end, as before. The
  option changes what the
  signature loads as, so it is part of the key of the signature image and
  of snapshots, and the image built into `pathos` is made with it.
- **Not changed: `declare-fun` is an error in a proof.** `pathos` reads
  proofs with `pathos-eo`'s front end, which follows Ethos, and in Ethos's
  `src/cmd_parser.cpp` (lines 50-63 at `REFERENCE_REV`, and 111 for `get-`) `declare-fun`,
  `assert`, `define-fun`, `define-const`, `define-sort`, `check-sat`,
  `check-sat-assuming`, `reset-assertions`, `set-logic`, `set-info` and the
  `get-` commands are command names only when `d_isReference` is set, that
  is in a reference (`.smt2`) file; `command_token` in
  `crates/pathos-elab/src/cmd_parser.rs` copies that (`is_reference`). In a
  proof, `(declare-fun f (Int) Int)` gives the error "Expected Eunoia
  command, got `declare-fun` (SYMBOL)." logos reads `(declare-fun n (args) ty)` in a
  proof as a symbol of type `(-> args… ty)` (`Logos/Parser/Core.lean`,
  line 1495). cvc5's proofs declare their symbols with `declare-const` and
  a `->` type: of the 1,251 proofs of the corpus (the five directories of
  the verdict comparison), 0 use `declare-fun` and 1,178 use
  `declare-const` (375 of the 400 in `corpus/`). The difference costs
  completeness only, never soundness: `pathos` stops with an error instead
  of giving a verdict. A proof written by hand can say `(declare-const n
  (-> args… ty))` instead, which both read alike.

`pathos-eo` keeps Ethos's reading of literals and names, and its capture (see
[ethos-differences.md](ethos-differences.md), "Ethos behaviour that pathos
reproduces").

## Where `pathos` and logos read a proof differently

The aim is the same verdict, not the same terms: constants are numbered in
another order, premises may be found at another distance, and names that
logos keeps with their bars (`|x|`) are plain names here.

| Input | logos | `pathos` |
| --- | --- | --- |
| A rule logos leaves out (`trust`, the rules about `lambda`); with the CPC of logos `a3232131`, also a term with `lambda` | Parse error | Error: the checker for CPC has no symbol, or no rule, of that name |
| An `assume` after the first step | Parse error | Error, for the same reason: the checker takes the assumptions first |
| `set-info` | Parse error | Error: not a command of a Eunoia proof (`Expected Eunoia command`) |
| `declare-fun` | Read, as a symbol of type `(-> args… ty)` | Error, as for `set-info`: in Ethos's front end it is a command of reference files only. Completeness only; `(declare-const n (-> args… ty))` is read by both. See above |
| `declare-parameterized-const`, `program`, `declare-rule` | Parse error | Error, as in Ethos since cvc5/ethos#315: commands only of signatures |
| An `eo::` symbol | Parse error (cvc5/logos#556) | Error, as in Ethos since cvc5/ethos#315: `:` is a symbol character only in signatures |
| `set-option`, `declare-consts`, `echo`, `exit`, `reset`; `declare-const` or `define` with attributes | Parse error | Error, for the same reason (`logos_commands`) |
| An ill-typed term | Read; the checker rejects the step (`incorrect`) | Error from the front end, with Ethos's message |
| A use of a parametric datatype that logos's parser cannot resolve | The term is stuck: `incorrect` | Read, when the types determine the instance |
| A symbol the proof declares under the name of a CPC operator | Chosen by type | Chosen by Ethos's overloading |
| A control character other than whitespace in a quoted symbol, or a byte from 128 up in a symbol that is not quoted | Read | Error, from Ethos's lexer |
| A macro whose body binds `x` with a variable list given as a term, `(forall (@list (@var "x" Int)) ...)`, applied to an argument that mentions a bound `x` | Read: the argument is captured (logos binds names only for a sorted variable list) | Refused: the binders of a macro's body are found on its term, whether written with a sorted variable list or a list term; an application whose head has parameters is taken to be a binder of anything |

## What depends on the stage

The adapter uses only what the stage's `README.md` documents under "Using
the artifact in Pathos": `Store::new` with `Limits`, `literal`, `raw`,
`boolean`, `apply`, `named`, `construct`, `Constructor::from_name`,
`arity` and `is_user`, `check_proof`, `Verdict`, and, for the measurements,
`set_caching` and `cache_stats`. It also relies on these conventions, which
a change of the stage could break:

- the names of the embedding's constructors (`$emb_Apply`, `$emb_UConst`,
  `$emb_cmd.step`, `$emb_al.cons`, `$emb_edd.cons`, ...) and their fields;
- a rule `a-b` being the constructor `$emb_r.a_b` (a test checks that no
  two rules of CPC then share one);
- the head of the assumption list being the assumption pushed last;
- a premise index counting from the top of the state.

`--explain` goes further: it calls the generated functions for
`$eo_invoke_assume_list`, `$eo_invoke_cmd` and `$eo_state_is_refutation`
one command at a time, to say which command the checker does not accept. It
is kept in `explain.rs`, apart from the adapter, and never decides a
verdict.

The crate is written for Charon and Aeneas ([aeneas.md](aeneas.md)), as
it has been since milestone 28: its generated functions are in modules
`generated::part0` to `part12`, still reached as `generated::f`, and the
literal's variants are `Lit::Boolean` and `Lit::Str`. `Store::named`,
`Constructor::from_name` and the other functions that work on names are
in its `front.rs`, which is not translated.

## Proofs that are not proofs

A proof is untrusted text, and `pathos` must answer any of it with a
verdict or an error. [panics.md](panics.md), in its section "pathos (the
CPC checker)", lists every place in `crates/pathos` that could panic and
why no proof or command line reaches it; `scripts/check-panics` keeps that
list tied to the commit it was made at. `scripts/fuzz-cpc` runs `pathos` on
mutated proofs of the harness's safe corpus and reports every run that ends
otherwise than in a verdict or an error. The generated checker is not part
of that audit; it is what the proofs are about ([proofs.md](proofs.md),
"What is proved").

One consequence for what `pathos` reads: a constructor, selector, tester or
updater of a parametric datatype used at an instance of another datatype,
such as `((_ is cons) b)` for `b` of type `(Box Int)`, is an error
(`... is used at the type ..., which is not an instance of its datatype`),
although CPC types it and Ethos accepts it: the checker's datatypes are
declared instance by instance, and that instance has no such member.

## Comparing with logos

`scripts/compare-logos` runs `pathos` and logos on the harness's proofs
from a cvc5 built in safe mode and lists every proof on which the verdicts
differ; with `--perf` it also times `pathos-eo`, `pathos-eo` with a
snapshot, and Ethos. Every run is under a memory cap and a time limit.

## Measurements

These figures are dated: they were measured once, on 2026-11-18, before
the proofs, and not since. Among what has changed: the checker's stack
and default depth (16,384 then, 262,144 now, since Ethos `60e3e86c`),
the CPC it is compiled from (logos `a3232131` then, `c88e4c2d` now, which
translates `lambda`), and the generator and runtime (for example how lists
are built, cvc5/ethos#303 and #304). `scripts/compare-logos` measures them
again.

On the development machine (Linux x86-64, 20 cores), on 2026-11-18, with
the checker generated from Ethos `cc027fc` (branch `m28-aeneas` of the
fork: Ethos's main `e51f527c` with the generator and runtime of milestone
28) and logos at `LOGOS_REV`. One run of `scripts/compare-logos --perf`
for each corpus (the second with `--large --timeout 300`) ran all six
rows, each run of each checker under an 8 GiB cap, one process at a time;
the reports are `target/compare-logos/safe-all-m28.json` and
`large-all-m28.json`. Ethos is the harness's release build of `b8d65127`
(there is none of the current `REFERENCE_REV`; the checker's code is the
same). Times are sums of wall-clock times measured to 0.01 s, so within a
table they compare. Nothing else of this work ran at the same time, but
the times of the large proofs were about a tenth higher than in a run of
`pathos` alone an hour before (139.5 s for the 39 it decides, 150.5 s
here).

### The 400 proofs of the safe corpus (120 s per run)

| Checker | correct | incorrect | error | timeout | Time on the 376 proofs every checker decided | Time on all 400 | Largest peak memory |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `pathos` | 383 | 1 | 16 | 0 | 10.1 s | 10.8 s | 0.09 GiB |
| logos | 377 | 2 | 15 | 6 | 26.8 s | 880.9 s | 3.06 GiB |
| `pathos --no-cache` | 375 | 1 | 16 | 8 | 124.1 s | 1084.3 s | 0.08 GiB |
| `pathos-eo` | 400 | 0 | 0 | 0 | 16.9 s | 18.7 s | 0.02 GiB |
| `pathos-eo --snapshot` | 400 | 0 | 0 | 0 | 9.6 s | 10.9 s | 0.02 GiB |
| Ethos | 400 | 0 | 0 | 0 | 28.7 s | 31.6 s | 0.08 GiB |

`pathos`'s verdict on each of the 400 is the one it gave before milestone
28 (`target/compare-logos/safe-pathos-d83d2ab6.json`). Most of its time is
starting: a run on a small proof takes about 25 ms. Its slowest proofs are
`regress0__bv__bv-options4` (0.86 s; `pathos-eo` 1.12 s, Ethos 1.90 s),
`regress1__sets__setofsets-disequal` (0.52 s) and
`regress1__bv__fuzz18.smtv1` (0.40 s), and on none is it both twice as
slow as `pathos-eo` and half a second slower.

`pathos` says `correct` on no proof that Ethos does not accept. It differs
from logos on seven proofs:

| Proofs | logos | `pathos` | Why |
| --- | --- | --- | --- |
| `regress1__auflia__bug330`, `regress1__bvdiv2`, `regress1__bv__proj-issue438-prerewrite-fixed-point-original`, `regress1__datatypes__acyclicity-sr-ground096`, `regress1__fmf__with-ind-104-core` | timeout | `correct`, each in under 0.2 s | The compiled checker caches types and program results; logos computes them again for each occurrence of a shared subterm. `pathos --no-cache` runs out of time on all five too. (`with-ind-104-core` took logos 106.7 s on 2026-11-17, under the limit.) |
| `regress1__proofs__base-lfsc-treesize` | timeout | error | The proof uses `lambda`; logos does not get as far as refusing it. |
| `regress1__datatypes__dt-param-card4-unsat` | `incorrect` | `correct` | logos's parser leaves a term of the block `((Pair 2) (Color 0))` stuck ([cvc5/logos#510](https://github.com/cvc5/logos/issues/510)). Ethos accepts the proof. |

The 16 errors are the 16 proofs with `lambda`. (These figures are with the
CPC of logos `a3232131`. Since logos `bdcbd95f` (#517, #519), the CPC the
checker is compiled from translates `lambda`, and `pathos` checks a term
with `lambda` rather than refusing it; the corpus has not been run again
with it.) The one `incorrect`, which
logos shares, is `regress1__quantifiers__RND_4_16`: both stop at
`(assume-push @p2020 ...)`, whose formula is a `forall` with a variable of
an outer quantifier free in it (`?y2`). The checker accepts only closed
formulas as assumptions; Ethos has no such condition and accepts the proof.

### The 41 large proofs of the safe corpus (300 s per run)

| Checker | correct | timeout | error | over the 8 GiB cap | Time on the 30 proofs every checker decided | Time on the 40 that `pathos`, `pathos-eo` and Ethos decide | Largest peak under the cap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `pathos` | 39 | 0 | 1 | 1 | 28.3 s | 150.5 s | 2.74 GiB |
| logos | 30 | 9 | 1 | 1 | 544.6 s | | 2.70 GiB |
| `pathos --no-cache` | 33 | 6 | 1 | 1 | 468.6 s | | 2.51 GiB |
| `pathos-eo` | 40 | 1 | 0 | 0 | 29.7 s | 255.0 s | 3.64 GiB |
| `pathos-eo --snapshot` | 40 | 1 | 0 | 0 | 29.4 s | 255.2 s | 3.64 GiB |
| Ethos | 40 | 0 | 0 | 1 | 60.6 s | 564.6 s | 2.52 GiB |

`pathos` says `correct` on no proof that Ethos does not accept, and gives
no other verdict on any of the 41: where it finishes, it agrees with Ethos.
(The peaks of `pathos-eo` are on `hole10`, which it does not finish; on the
proofs it finishes its largest is 0.47 GiB.)

- **Time**: half of Ethos's total is one proof, `regress4__bug143.smtv1`
  (287.2 s; `pathos-eo` 125.4 s; `pathos` 24.3 s). On
  `regress4__comb2.shuffled-as.sat03-420.smtv1`, with 112,463 assumptions,
  `pathos` takes 47.0 s, `pathos-eo` 41.4 s and Ethos 91.2 s; on
  `regress3__hole9.cvc` 24.0 s, 33.4 s and 73.3 s; on
  `regress3__bv-fuzz17.smtv1` 10.8 s, 10.0 s and 18.3 s.
- **logos** runs out of 300 s on nine proofs that `pathos` finishes, in
  between 0.2 s and 47 s; `pathos --no-cache` runs out of time on six of
  the nine.
- **Memory**: `pathos` now uses about what Ethos does on the largest
  proofs (`hole9` 2.74 GiB against 2.47, `comb2` 2.71 against 2.15,
  `bug143` 2.65 against 2.52), where before milestone 28 it used two to
  three times that (6.21 GiB on `bug143`).
- **Errors**: `regress1__arith__issue9427-cdiv-def` uses `lambda`.
  It is the only error. `regress3__friedman_n4_i5.smtv1` and
  `regress4__C880mul.miter.shuffled-as.sat03-348.smtv1` need a depth of
  11,493 and 9,381 at least, under the default of 16,384 (1.6 s and 2.3 s,
  with peaks of 0.12 GiB and 0.18 GiB). Each has a single assumption;
  which function nests that deep was not looked into.
- **`regress3__hole10.cvc`** (475 MB) fits under 8 GiB for neither `pathos`
  nor Ethos, and `pathos-eo` runs out of 300 s on it at 3.64 GiB. It was
  not run again under a larger cap; with the checker of milestone 27, alone
  under a 32 GiB cap with ten minutes, Ethos was `correct` in 435 s with a
  peak of 21.96 GiB and `pathos` was out of time at 12.70 GiB.

### Before and after milestone 28

Milestone 28 rewrote the generator and the runtime so that Charon and
Aeneas translate the checker ([aeneas.md](aeneas.md)). `pathos` built
before it (main at `565c786`, the checker from Ethos `d83d2ab6` with
#277) and after it were timed in turn, three times each on the 400 and
once on the large proofs, `pathos` alone on the machine
(`scripts/compare-logos --perf --only pathos`):

| | Before | After |
| --- | --- | --- |
| The 400, all runs | 12.5 s, 12.3 s, 12.0 s | 9.5 s, 9.3 s, 9.3 s |
| The 39 large proofs it decides | 211 s | 139.5 s |
| Largest peak memory under the cap | 6.21 GiB | 2.74 GiB |
| Building `pathos` (release) | 63 s | 24 to 28 s |

Every verdict is the same. The memory is mostly the runtime's own table
of terms, which replaced a hash map of boxed terms; the build is faster
because the generated functions are smaller and in thirteen modules.

### The caches

Without its caches of types and of program results `pathos` runs out of
120 s on eight of the 400, each of which takes under a second with them,
and out of 300 s on six of the large proofs; on the proofs every checker
decides it takes twelve times as long on the 400 and seventeen times on
the large ones.

Not every program cache pays for itself, though. rust-meta caches each
program in a recursive cycle; `scripts/generate-cpc` tells it not to cache
seven of them (`cpc_no_cache` there): `$poly_add`, `$poly_merge_pairs`,
`$get_arith_poly_norm_summands`, `$mk_nary_cong_rhs`, `$mk_trans`,
`$extract_antec_rec` and `$lower_not_and`. Each is a list walk with one
recursive call on every path, whose arguments seldom repeat (2 to 13% of
their 14 million lookups on the corpora hit), so a lookup and an insertion
at every element cost more than the hits save. It also caches one program
that is in no cycle (`cpc_cache`), `$eo_is_list_nil`: 40 million calls on
1,160 distinct arguments. Measured on 2026-12-06 (release builds on one
core, five rounds alternating with the build before), the large proofs
(hole10 aside) take 3.4% less time (bug143 19% less), the MBO proofs 7.3%
less and the 400 0.8% less, and the large proofs' peak memory adds up to
3% less, the MBO proofs' 6% less; every output is the same. Dropping a
cache that saves more than it costs shows too: without one for
`$chain_m_resolve_rec` (10% of its lookups hit, but a hit saves the rest
of a resolution chain) the large proofs take 13% longer. A program that
recurses more than once on the same term (`$eo_to_smt`,
`$get_arith_poly_norm`, `$eo_is_closed_rec`) must keep its cache: on
shared subterms it would take exponential time without one.
