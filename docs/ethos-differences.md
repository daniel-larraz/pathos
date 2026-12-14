# Differences from Ethos

pathos's front end (the lexer, the parser and elaboration, in
`crates/pathos-syntax`, `-term`, `-check` and `-elab`) reads a proof as
Ethos does, and `pathos` builds its checker's input from what it reads;
`pathos-eo`, the interpreter for any Eunoia signature, is that front end
with Ethos's checker reimplemented. The front end is not verified
([trust.md](trust.md)): that it matches Ethos, which the comparisons with
Ethos check, is part of the case for it. This file has two lists. The
first is behaviour of Ethos that looks like a bug and that pathos
reproduces, so as to stay comparable with the reference. The second is
where pathos does not behave like Ethos.

The reference is Ethos `4ee814e0` (cvc5/ethos main, 2026-12-09, version
0.3.0; #323, faster compiled checkers, after #319, #321, #322 and #324,
after #320, rust-meta's runtime, after `60552d6d`, #315, a tighter parser,
with #316 and #317, rust-meta's runtime and caches, and #318, lean-meta,
after `4387d4c6`, #313, reference checking of `let`, and #314, rust-meta,
after `97ce8fce`, #311, a trace line, after `10a4a049`). Its checker (`src/`) differs from that of `bde41a79` (2026-11-23) by #284 (the
configurable maximum code point), #292 (`define-fun` in reference files),
#296 and #297 (`eo::concat` and `eo::extract` past `2^32 - 1` characters or
bits are errors), #278 (`as` on symbols that are not ambiguous), #301
(the datatypes of one `declare-datatypes` must have distinct names), #307
(the nil of an overload is computed for the overload being tried), #309
(no character of a string literal or a quoted symbol is dropped, and a
tab, line feed or carriage return in a string literal is an error; a
reference file has exactly one `check-sat` or `check-sat-assuming`, and
the commands after it do not change its assertions), #313 (`let` is
read only in reference files, so in a proof it is an unknown symbol, and
`--no-parse-let` is about reference files only; in a reference file, a
binder inside a `let` whose term has the bound variable free is an error)
and #315 (`:` is a symbol character only in signatures, so the `eo::`
symbols are read only there: in a proof or a reference file `eo::add` is
the symbol `eo`, unknown, or an error at `::`, each with a note saying
why; and `program`, `declare-rule` and `declare-parameterized-const` are
commands only in signatures, an error in a proof), #319 (an input file
named `*.eo` is an error unless `--parse-signature` is given; files
included by `include` or `--include` are not affected), #321 (in a
reference file, `((_ f i1 ... in) a1 ... am)` is the single application
`(f i1 ... in a1 ... am)`, so that an overload of `f` is resolved by all
the arguments, not by the indices only) and #322
(`--reference-define-fun-ho` is replaced by
`--reference-define-fun=quant|ho|macro`, which `set-option` also sets,
the first option of Ethos whose value is not Boolean; with `macro`,
`define-fun` and `define-const` in reference files are macros, and an
expansion that would capture a variable, a use of a defined function
other than as the head of an application to one argument per parameter,
or the name of a defined function given to another symbol, is an error).
"Probed" means the behaviour was compared with the reference binary on a small
input; the others follow from reading the C++.

## Ethos main since the reference

Ethos main is `01cb82e7` (2026-12-14), five commits past the reference,
at which the compiled checkers are also generated. Of the five, only #328
changes the checker (`src/`) and `tests/`; #325, #327 and #329 change
ethos-eoc and rust-meta, #326 the platforms Ethos supports. pathos follows
#328, so that the comparisons `scripts/drift` makes (`tests`, `cli`,
`bignum`, `fuzz`) agree everywhere at `01cb82e7`; the harness compares
with it once `REFERENCE_REV` moves. #328:

- **Lists the checker builds are not collapsed.** The premises of a
  `:premise-list` rule and the lists of `:arg-list`, `:binder` and
  `:let-binder` applications are built as lists of the operator
  (`State::mkList(op, args)`, `Checker::mk_op_list`), also when they have
  one element and the operator is marked
  `:right-assoc-non-singleton-nil` or `:left-assoc-non-singleton-nil`: one
  premise `F1` is `(and F1 true)`, so that one premise `(and F1 F2)` is no
  longer the two premises `F1` and `F2`. No premises is the nil, as
  before. What the user writes is unchanged (`(and a)` is `a`), and a
  single `:list` argument of an `:arg-list` operator is still the list
  itself. The operator's own attribute is used even if its name has been
  overloaded since.
- **Errors where the rule or constant is declared.** The operator of
  `:premise-list` must have a ground nil terminator (`Expected an n-ary
  operator with a ground nil terminator for :premise-list, got <op>`; a
  `:right-assoc` operator, or a nil with parameters) and take formulas as
  its elements (`Expected an operator that takes formulas as its elements
  for :premise-list, got <op>`, when the list of `true` does not type
  check). The operators given to `:premise-list`, `:chainable`,
  `:pairwise`, `:arg-list`, `:binder` and `:let-binder` (both of its
  pair) must be symbols that are not overloaded at that point, the first
  declaration of an overloaded name included (`Expected a symbol that is
  not overloaded for <keyword>, got <op>`), so `as` and `eo::as` cannot
  pick one; the name may be overloaded afterwards. `define` of a name that
  is already bound is an error (`Cannot define <name>, since the symbol is
  already bound`); `define-fun`, `define-const` and `eo::define` are not
  affected.
- **The attributes of a deleted term are erased.** Ethos erased them only
  for symbols, so that the proof of a step whose name was reused, marked
  as overloaded, passed the mark on to whatever term was allocated in its
  place after the scope ended. pathos never deletes a term and never had
  that bug; it now takes the mark off such a proof when its scope ends and
  no name is bound to it any more, as Ethos's deletion does (see "Not
  observed, but possible" below).

None of this changes what `pathos` reads in the CPC: its `and` is
`:right-assoc-nil`, `@list` and `@tlist` are `:right-assoc-nil`, none of
the operators it gives these attributes is overloaded, and its signature
defines no name twice (Ethos accepts `Cpc.eo` unchanged, and ethos-eoc's
Lean for it is the same). On the 400 proofs of the corpus, `pathos`
prints the same as before #328 was followed. A cvc5 proof that `define`d
a name already bound, or reused a step name, would now be treated as
Ethos treats it; cvc5 writes neither.

## Reported to Ethos

What looked like a bug in Ethos `9217112f` was reported upstream on
2026-11-14, with a reproducer and the cause in the source: [#257](https://github.com/cvc5/ethos/issues/257), [#258](https://github.com/cvc5/ethos/issues/258), [#259](https://github.com/cvc5/ethos/issues/259), [#260](https://github.com/cvc5/ethos/issues/260), [#261](https://github.com/cvc5/ethos/issues/261), [#262](https://github.com/cvc5/ethos/issues/262), [#263](https://github.com/cvc5/ethos/issues/263), [#264](https://github.com/cvc5/ethos/issues/264), [#265](https://github.com/cvc5/ethos/issues/265), [#266](https://github.com/cvc5/ethos/issues/266), [#267](https://github.com/cvc5/ethos/issues/267), [#268](https://github.com/cvc5/ethos/issues/268); the trie removal (terms that Ethos took out of its term table while they were still in use, so that equal terms became distinct) on 2026-11-15: [#271](https://github.com/cvc5/ethos/issues/271).
All were fixed by [cvc5/ethos#272](https://github.com/cvc5/ethos/pull/272)
(`c7d3db90`, Ethos 0.2.6), and pathos followed in milestone 26: the rows
that described them are gone from the tables below, and where pathos gave an
error of its own for an input on which Ethos crashed, it now gives Ethos's.
The trie fix needed no change in pathos, which never deletes a term. What is
still listed was not reported, or is still there. When Ethos changes again,
the drift job ([maintaining.md](maintaining.md), "Keeping up with Ethos") goes red, and
pathos follows in a milestone of its own.

## Ethos behaviour that pathos reproduces

| Behaviour | Where in Ethos | Checked |
| --- | --- | --- |
| A symbol stays marked as overloaded after the scope of its overloads ends. Applying it then warns `No overload found when constructing application`. | `State::popScope` removes the overload list but not the flag in `AppInfo`. | Read; not reproduced (2026-11-14): the flag is set on the inner declaration only, and its name is unbound when the scope ends, so no input was found that applies it again |
| In `step`, `:args` before `:premises` means the premises are not read, and the command then fails on the `:premises` keyword. | `CmdParser` reads the keywords in a fixed order. | Probed |
| A `:chainable`, `:pairwise` or `:arg-list` operator whose constructor term cannot be computed is applied to Ethos's null expression, printed `[NONE]`: `(= d)` becomes `([NONE])`. Such a term fails to type check with `Unknown kind NONE`. | `State::mkApplyAttr` uses the null `Expr` without checking it. pathos has the same term (`Kind::Null`). | Probed |
| A failed program application is not tried again in the same evaluation, so `*** Bad number of arguments ...` and `No program defined for ...` appear once per evaluation, not once per occurrence. | `TypeChecker::evaluate` stores the null result in its cache of program applications. | Probed |
| An `eo::` operator applied to the wrong number of arguments is not evaluated; each attempt warns `Wrong number of arguments when applying literal op <kind>, <n> arguments ([<arguments>])`. A recursive program whose `eo::ite` condition is such an application, e.g. `(eo::is_eq x)`, never stops: it warns on every call. | `TypeChecker::evaluateLiteralOpInternal` returns the null expression, and the application stays as it is. | Probed (stopped after 20 seconds and two million warnings) |
| The nil terminator of an operator with a parameterized terminator is found through the operator's type even if that type does not have two arguments: for `(-> T L)` the "second argument type" is the first child of `L`. | `TypeChecker::evaluateNil` asserts the shape only in debug builds. | Probed |
| A byte from 128 up in a quoted symbol is a character of its own in the name of a bound variable, which is read as a string literal of the symbol's bytes: `\|é\|` is the variable named `"\u{c3}\u{a9}"`, not `"\u{e9}"`. (Until #309, these bytes, and a raw tab, line feed or carriage return, were dropped, from names and string literals alike, so that `\|a<tab>b\|` and `ab` were one variable; in a string literal the parser refuses them now.) | `String::toInternal` adds each `char` of the text as its value (`addCharToInternal`), and `State::getBoundVar` names the variable with a string literal of the symbol. | Probed (2026-12-04, Ethos `10a4a049`): `(forall ((\|é<newline>\| Int)) ...)` prints its variable as `(eo::var "\u{c3}\u{a9}\u{a}" Int)`. Only `pathos-eo`: `pathos` decodes the name as UTF-8, as logos does ([pathos-cpc.md](pathos-cpc.md)) |
| Substitution can capture: a bound variable is `(eo::var "x" T)`, one for each name and type, and `eo::define` and a `define` with parameters put the value or argument in place without renaming, so a binder of `x` in the body captures an `x` the value has free: `(forall ((x Int)) (f x))` with `(define f ((y Int)) (forall ((x Int)) (= x y)))` is the term `(forall ((x Int)) (forall ((x Int)) (= x x)))`. Since #313 this is intended (the user manual says so), and `let`, which is now read in reference files only, refuses a binder of a variable free in the term of an enclosing `let`; before, `(forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y))))` captured too, in proofs as well. Since #322, a `define-fun` of a reference file read as a macro (`--reference-define-fun=macro`) refuses an expansion that would capture, as `let` does. | `State::getBoundVar` makes one variable of a name and type; macro application substitutes with `TypeChecker::evaluate`; `ExprParser::ensureNoLetCapture` checks `let`, `ExprParser::ensureValidMacroApp` reference macros. | Probed (2026-12-04, Ethos `6a4c7d13` with CPC): both refutations of those equalities were `correct`, a proof of a false statement; at `4387d4c6`, the regression `tests/define-capture.eo` checks that `define` and `eo::define` still capture (since #315, `eo::define` is read only in signatures). Not reported. Only `pathos-eo`: `pathos` refuses such an input with a parse error, as logos does since cvc5/logos#552 ([pathos-cpc.md](pathos-cpc.md), `refuse_capture`) |

## Where pathos differs

### Allowed by the harness

- pathos does not print the `Fatal failure within <function> at <file>`
  line, does not abort, and exits with status 1 on any error.
- Where Ethos's evaluator stops the run (`EO_FATAL`: `eo::concat` and
  `eo::extract` past `2^32 - 1` characters or bits, #296 and #297), pathos
  leaves the term unevaluated and finishes the command, then reports the
  first such error in place of the command's outcome. Nothing it would
  write in between is written: warnings stop at the error, and the
  plugin's events of that command are dropped.
- pathos reads each input file into memory before lexing it.

### Inputs on which Ethos has undefined behaviour or crashes

pathos gives a defined result on these; the harness cannot compare them
meaningfully. None is in the corpus.

| Input | Ethos | pathos |
| --- | --- | --- |
| The nil terminator of an operator whose type is not a function type, or has too few children for the rule above | Reads past the end of the type's children | The terminator is not found |
| `step-pop` when the assumption scope holds no assumption | Reads past the end of a vector | The step fails to check |
| Recursion deeper than the stack: a literal type rule that asks for the type of its own literal (`(declare-consts <numeral> (eo::typeof eo::self))`), a chain of several thousand declarations whose types or constructor terms each use the one before, or includes nested several thousand deep. See below. | Segmentation fault | `thread 'main' has overflowed its stack`, and the process aborts |

#### Recursion deeper than the stack

pathos walks terms, evaluates programs, matches and prints without
recursion (design decision 8), so the depth of a term or of a program's
calls is not limited by the stack (nor is it in Ethos: both read a term
1,000,000 applications deep). Three recursions remain in pathos, each
where Ethos has the same one:

- typing a term evaluates its type, and evaluating `eo::typeof` types a
  term (`typing.rs` and `eval.rs`);
- building an application of an operator with a constructor term builds the
  constructor term's own application first (`build.rs`);
- an `include` reads the included file inside the command that names it.

Their depth is the length of a chain of declarations or files, or the
number of steps of a program in a type that asks for the type of a term
whose type runs the program again; it is not the size of a term.

How deep they can go depends on the stack. Ethos runs on the main thread,
whose stack is 8 MiB on Linux and macOS (or what `ulimit -s` says) and is
fixed in the executable on Windows (2 MiB as MinGW links it). pathos runs
the checker on a thread of its own with a 64 MiB stack on every platform
(`pathos_elab::on_checker_thread`), so its depths are about the same
everywhere and do not follow `ulimit -s`. The longest chain each gets
through, in release builds, measured by `scripts/platform-probe` in CI
(run 43634777751), to within 2%:

| Platform | `f<i>` of type `(eo::typeof (f<i-1> x))` | `f<i>` declared `:pairwise f<i-1>` | `f<i>.eo` holding `(include "f<i+1>.eo")` |
| --- | --- | --- | --- |
| Linux x86-64 | Ethos 4,800; pathos 47,100 | 12,500; 159,700 | 232; over 20,000 |
| Linux arm64 | 10,240; 45,600 | 23,600; 159,700 | 464; over 20,000 |
| macOS x86-64 | 6,300; 48,600 | 15,600; 153,600 | 236; over 20,000 |
| macOS arm64 | 6,300; 44,000 | 15,600; 159,700 | 236; over 20,000 |
| Windows x86-64 | 1,100; 38,400 | 2,900; 112,600 | 56; over 20,000 |
| Windows arm64 | 780; 41,500 | 1,900; 143,400 | 56; over 20,000 |

(Linux x86-64 is the development machine; the include chain was tried up
to 20,000 files.) Past its depth Ethos dies of a segmentation fault (on
Windows, exception `0xC00000FD`) and prints nothing; pathos prints
`thread 'main' has overflowed its stack` and aborts. Two more shapes have
no depth to measure:

| Input | Ethos | pathos |
| --- | --- | --- |
| `(declare-consts <numeral> (eo::typeof eo::self))`, then a numeral | crashes always (the recursion has no end) | aborts always |
| A constant `g` of type `(P n)`, where `(P n)` is `(eo::typeof (g (eo::add n -1)))`, applied to 1000000 | crashes | aborts |

So on these shapes, on every platform, every input that stops pathos also
crashes Ethos, and pathos accepts many on which Ethos crashes. A Rust stack overflow is a
controlled abort (the stack has a guard page), not undefined behaviour, but
the run ends without an error message. Making these three iterative is
possible and has not been done; nothing in the corpus nests declarations
more than a few levels.

### By platform

Ethos is built for Linux, macOS and Windows, each on x86-64 and arm64, and
it does not behave the same on all six. Where its behaviour is defined,
pathos does on each platform what Ethos does there. CI compares the two on
every one of them (the `tests`, `cli`, `bignum` and `fuzz` gates and
`scripts/platform-probe`; see [history/evidence.md](history/evidence.md), "Platforms").

Ethos behaviour that depends on the platform, and that pathos follows:

| Behaviour | Where | Why, in Ethos | In pathos |
| --- | --- | --- | --- |
| A CR before a LF is not part of the input: positions, string literals and `echo` are as if the file had LF line ends. A CR before anything else stays | Windows | Every stream is opened in text mode, and the C runtime translates | `pathos_syntax::textmode` |
| A Ctrl-Z byte (`0x1A`) ends a file or standard input; what follows is not read | Windows | Text mode again | the same |
| Every line written ends in CR LF: standard output and standard error | Windows | Text mode again | the same |
| The file named on the command line or in an `include` is looked up in the file system first and is known from then on by its full name: `Error: D:\dir\sub\f.eo:3.4: ...` where the other platforms print the name as given | Windows | `Filepath` is a `std::filesystem::path` there (`USE_CPP_FILESYSTEM`), and `makeCanonical` is `std::filesystem::canonical` | `path::resolve` |
| Spaces around an include's name are part of the name | Windows | Only the string implementation of `Filepath` trims | the same |
| Both `/` and `\` separate directories, and the same file under two spellings, or in another case, is included once | Windows | `canonical` gives one name per file | the same |
| Without a file argument and with standard input from the null device (a process started without input), the run ends with `Error: no input specified.`; elsewhere it reads an empty proof and answers `correct` | Windows | `isatty` is true for every character device there, not only for a console | `stdin_is_a_terminal` in `crates/pathos-eo/src/main.rs`. Without `unsafe` code pathos cannot ask for the kind of a handle; it takes a handle whose metadata call fails with `ERROR_INVALID_FUNCTION` for a character device, which is what the null device gives on both Windows platforms. A serial port or a printer as standard input was not tried |

Where pathos does not follow, or cannot tell:

- **Bytes above 127 written to a Windows console.** Ethos writes the
  bytes, and the console shows them in its code page. Rust's standard
  library writes to a console as Unicode and refuses bytes that are not
  UTF-8, so pathos writes such text there with each byte as the Unicode
  character of the same number (`textmode::write`): the same picture as
  Ethos's under a Latin-1 code page, another one under, say, code page 437.
  Bytes that happen to be valid UTF-8 are shown as the characters they
  encode. Matching the code page needs the console API, which pathos
  cannot call without `unsafe` code. Only a console is concerned: to a pipe
  or a file pathos writes the bytes, as Ethos does, and that is what every
  gate compares. Tested with a stand-in for the console, not on one.
- **File names outside Latin-1 on Windows.** Ethos gets its arguments in
  the process's code page and passes them on as bytes. pathos gets them as
  UTF-16 and keeps each unit below 256 as one character
  (`latin1::from_os`), which is the same thing for ASCII and for 0xA0 to
  0xFF under code page 1252; any other character becomes `?`, as Windows
  itself substitutes one that the code page lacks. A file whose name has
  such a character cannot be opened by either. Not probed.
- **`C:name` in an include on Windows** (a drive with a relative path):
  C++'s `/=` keeps the includer's directory when the drive is the same,
  Rust's `PathBuf::push` does not. Not probed.
- **`ulimit -s`.** Ethos gets deeper with a larger stack limit; pathos's
  stack is fixed at 64 MiB (see "Recursion deeper than the stack").

### Size limits

An input can ask for more memory than there is, in both checkers:
`(declare-sort S 4294967295)` (a type constant of that arity), printing a
bit-vector literal of width 2^32 - 1, `(eo::pow 3 4294967295)`, or
`eo::list_repeat` with such a count. pathos then aborts with Rust's `memory
allocation of <n> bytes failed`, or the system kills it; Ethos throws
`std::bad_alloc` or is killed.


pathos's terms are 32-bit handles. An input that needs more than 2^32 - 1
terms, or more than 2^32 - 1 children of non-binary terms in total, ends with
`Term store limit exceeded: <which>` after the command that hit the limit.
That takes tens of gigabytes of memory. Ethos has no such limit and no such
message; it runs until memory is exhausted.

The store also refuses a term with a number of children that its kind
cannot have: an application without a head, a lambda, a parameterized term
or a quoted type without its two (or one) children, a proof term without its
formula. Nothing in pathos builds such a term, and no input is known that
makes it try; if one did, the command would end with `Internal error: a term
with a number of children that its kind cannot have`. The check is there so
that the code which takes such terms apart need not rely on how each caller
builds them.

### Not observed, but possible

- **`eo::hash` and `eo::cmp`.** Ethos numbers terms as `eo::hash` first sees
  them and forgets a term's number when it deletes the term. pathos never
  deletes terms (design decision 2), so a term that Ethos deleted and built
  again keeps its old number in pathos and gets a new, larger one in Ethos.
  A program whose result depends on `eo::cmp` of such a term could behave
  differently. All 630 harness cases agree.
- **The overload mark of a proof.** The proof bound by a `step` whose
  name was reused is marked as overloaded, and an application of that
  proof as a function warns `No overload found when constructing
  application`. Ethos erases the mark when it deletes the term (since
  #328), that is, when nothing refers to it any more. pathos never deletes
  terms, so it takes the mark off when the scope of the overload ends and
  no name in the symbol table or in another overload is bound to the
  proof. Where Ethos keeps the term alive for another reason (a cache, say)
  and the same proof is built again, Ethos would still warn and pathos not.
- **Order by address.** Ethos orders some maps by the address of a term;
  pathos orders them by creation (design decision 7). The order shows in the
  `Context [...]` line of type errors and in the order of warnings about
  parameter attributes. On two probes with two and three entries in a
  context the two agreed; presumably Ethos allocated the parameters at
  increasing addresses, which it need not do. Nothing in the harness depends
  on it.

### Options

- `--stats`, `--stats-all` and `--stats-compact` print Ethos's statistics
  with these numbers pathos's own (the harness masks them):
  - the times;
  - `mkExprCount` and the `#mkExpr` of each rule: how many times the term
    store was asked for a symbol, literal or compound term. pathos builds
    terms in the same places as Ethos but not call for call, so the numbers
    are close to Ethos's and not equal;
  - `newExprCount`, `symCount`, `litCount`: the terms, symbols and distinct
    literals in the store, with the ones pathos makes at start-up (`true`
    and `false` among them, which Ethos does not count);
  - `deleteExprCount`: always 0, since the store never deletes a term.

  Rows are ordered by time and then count, as in Ethos, so their order
  differs from run to run in both. Rows equal in both come in the order
  their symbols were made; in Ethos, in the order of their addresses.
- Ethos keys the statistics by the address of the rule or program and holds
  no reference to it, and printing turns each address back into a term.
  That would read freed memory if a rule or program with an entry were
  freed, but none is: a program's definition, kept in its own `AppInfo`,
  contains the program (its cases apply it), and a rule's likewise, so
  their reference counts never reach zero, not even after `(reset)`.
  Checked on 2026-11-14 with Ethos built with AddressSanitizer, on a rule
  and a program used, then `(reset)`, then new ones used, under `--stats`
  and `--stats-all`: no error, and each entry printed under its own name.
  The regressions, the default corpus and the large proofs give the same
  rules, programs and counts in both.
- The columns of the rule table have fixed widths that a long number
  overflows, in Ethos and in pathos alike: a count of seven digits runs
  into the time after it, and a time of nine digits (100 s or more) into
  the next column. Since the times differ, the two outputs then differ in
  where the digits join. This happens on the two largest proofs
  (`regress3__hole10.cvc`, `regress4__bug143.smtv1`) under `--stats` and
  `--stats-all`; they are not part of gate 9. Since harness a2c80fd the
  harness drops the spaces between masked numbers and masks a count that
  ran into the time, so such rows compare equal; this was checked on rows
  of that shape, not rerun on those two proofs.
- `--write-snapshot=FILE` and `--snapshot=FILE` are pathos's own (signature
  snapshots, milestone 10); Ethos rejects them as unknown options. They are
  not in `--help`, which prints Ethos's text. A run with `--snapshot` prints
  what it would print without it, with these exceptions, all in the numbers
  that are pathos's own under `--stats`: the time of the steps a signature
  itself contains is not counted, and `mkExprCount` continues from the
  count of the run that wrote the snapshot. How a snapshot is used, and
  when it is ignored, is described at the top of
  `crates/pathos-elab/src/snapshot.rs`.
- A snapshot is trusted as the signature is. Its checksum finds damage, not
  forgery: a file made on purpose, with a checksum that fits, can hold
  rules that no signature gives, and so make pathos accept a wrong proof.
  It does not make pathos panic: reading such a file allocates no more
  than about 40 times its size, and the reader rejects what the checker
  would rely on without looking (a term with a number of children that its
  kind cannot have, a builtin whose kind is not a compound one, a program
  that is not a list of cases, a store without the checker's own builtin
  terms, a string that is not Latin-1). [panics.md](panics.md) lists the
  places, and [history/evidence.md](history/evidence.md) put the question of
  trust to the Ethos developers. `pathos` reads no snapshot.
- `--show-config` prints pathos's own name and version.
- `-t` and `-v` fail with `tracing not enabled in this build`, as a release
  build of Ethos does.

### The compiled CPC checker (`pathos`)

The generated CPC checker follows the CPC signature's desugared semantics
(`plugins/desugar/eo_desugar_native.eo`), as logos's Lean does, and not
Ethos's native checker. They could differ where the desugared programs differ
from the native checker; no input is known on which they do.

The one that was known, a `declare-datatypes` block that declares two
datatypes of the same name, `(declare-datatypes ((D 0) (D 0)) (((a (s1
Bool))) ((b (s2 Bool) (s3 Bool)))))`, with a proof that uses `s3`, was
`correct` for Ethos (each datatype its own symbol) and `incorrect` for
`pathos` and logos (`$eo_dd_lookup` finds the first `D` by name). It was
reported to Ethos as [#285](https://github.com/cvc5/ethos/issues/285)
(2026-11-20), and since #301 (closed 2026-12-01) Ethos refuses the block:
`Datatype D is declared more than once in the same declare-datatypes`.
`pathos` and `pathos-eo` give the same error (probed 2026-12-07, Ethos
`4387d4c6`, pathos `c9f578f`).

`eo::dt_constructors` and `eo::dt_selectors` are a case of the same split:
Ethos evaluates them natively, from its own record of the datatype, while
the compiled checker (and logos) calls the desugared programs
`$eo_dt_constructors` and `$eo_dt_selectors`, which look the datatype up in
its block with `$eo_dd_lookup` / `$eo_dd_resolve`. They could differ where
that lookup finds another datatype than Ethos's record, which a block with
distinct names rules out; no difference is known.
