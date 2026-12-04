> **Historical** (moved here 2026-12-03). The milestone plan of pathos as a Rust replacement for Ethos, which it no longer aims to be; it binds no work now. See the [README](../../README.md) and [trust.md](../trust.md) for what pathos is now.

# pathos: brief

pathos is a reimplementation of the [Ethos](https://github.com/cvc5/ethos)
proof checker in Rust. It has three goals:

1. **Behave exactly like Ethos:** same verdicts and same error messages, on
   the same inputs. A differential testing harness decides what "the same"
   means.
2. **Be memory safe**, unlike the C++ (see "Memory safety" below).
3. **Be about as fast as Ethos and use no more memory.**

pathos is done when the harness reports no differences, the memory-safety
requirements hold, and the performance gate passes.

Background, with measurements behind the design choices below:
[Ethos: current architecture and a Rust reimplementation](https://claude.ai/artifact/BXXqKmQ3n9p853PbNi8U6z)
(written 2026-11-12).

## The reference

- **Behaviour:** Ethos at `REFERENCE_REV` in `difftest.env`: `cvc5/ethos`
  main at `9217112f`, which includes PR #223.
- **Source:** `$ETHOS_HARNESS/src` (about 14,000 lines of C++). Read it, never
  change it.
- **Specification:** `$ETHOS_HARNESS/user_manual.md`. Where the manual and the
  C++ disagree, the C++ wins: match the binary.
- **Out of scope for now:** `$ETHOS_HARNESS/plugins` (the eoc compiler and the
  C++ signature compiler) and the plugin interface in `src/plugin.h`.

Where the main pieces are in the C++:

| Area | C++ files |
| --- | --- |
| Entry point, options, verdict | `main.cpp`, `state.h` (`Options`) |
| Lexer and tokens | `lexer.*`, `tokens.*`, `input.*` |
| Commands and terms | `cmd_parser.*`, `expr_parser.*`, `parser.*` |
| Terms, kinds, literals, attributes | `expr.*`, `kind.*`, `literal.*`, `attr.*`, `expr_info.h`, `expr_trie.h` |
| Symbol tables, scopes, overloads, proof state | `state.*` |
| Typing, matching, evaluation, list operators | `type_checker.*` |
| Numbers and strings | `util/` |

## The harness

`tools/difftest` on branch `difftest-harness` of `daniel-larraz/ethos`,
pinned in `difftest.env`. Its README says exactly what is compared: outcome,
error text without the C++ `Fatal failure within` line, and stdout unless the
run ends in an error. Exit codes are not compared.

`scripts/difftest <gate>` builds pathos in release mode and runs the
harness. It refuses to run if the harness checkout, the reference binary or
the proof corpus is not the pinned one. Inputs:

- Ethos's 230 regressions (`tests/*.eo`, `tests/*.smt2`), run without options.
- 400 cvc5 proofs from cvc5 `2107a003` (29 areas of cvc5's regressions),
  each including the full CPC signature.

## Design decisions

These were made deliberately; change one only with the user's agreement.

1. **Terms are `Copy` handles into an arena.** A `Term` is a `u32` index into a
   `TermStore`. Every term is hash-consed, so structural equality is `==` on
   handles. This replaces the C++'s reference-counted pointers.
2. **The arena never frees, to start with.** Measured on cvc5 proofs: never
   freeing used 2–16% more peak memory than Ethos and was never slower.
   Freeing everything recursively saved up to 44% memory but was up to 56%
   slower. A Rust arena prototype used 88 bytes per term against Ethos's
   about 215. If memory becomes a problem, add mark-and-sweep at proof-step
   or scope boundaries. Don't use `Rc` terms: dropping one frees its whole
   subtree, which is the slow policy.
3. **Term contents are enums.** Something like a `TermData` enum whose
   variants carry their data, a `Lit` enum for literals and an `EvalOp` enum
   for the `eo::` operators, instead of the C++'s single `Kind` plus a child
   vector and a `Literal` subclass with a hand-managed union. The exact
   variants are yours to design.
4. **Applications stay curried and binary.** `(f a b)` is
   `APPLY(APPLY(f, a), b)` in the C++. Partial application, nil terminators
   and the list operators depend on it.
5. **Errors are values.** `Result` with source spans everywhere; no
   `panic!` or `process::exit` on bad input. The binary maps errors to
   messages identical to the C++ ones. The exit code may differ from the
   C++, which aborts.
6. **No global state.** The store and the checker state are passed
   explicitly. The C++ has a static `State*`.
7. **Deterministic order.** The C++ orders some sets and maps by pointer
   address (`Expr::operator<`). pathos orders by term id, which is creation
   order. If the harness ever shows an output that depends on the C++'s
   address order, stop and report it rather than imitate it.
8. **Traversals are iterative.** Matching, typing and evaluation use explicit
   stacks, as in the C++. cvc5 proofs contain terms deep enough to overflow
   the call stack.
9. **Numbers use `malachite`** (`malachite-nz` for integers, `malachite-q`
   for rationals), wrapped in pathos's own types so the library can be
   swapped. It is pure Rust and denies `unsafe` except for an AVX2 FFT path
   used for very large multiplications. GMP, used through `rug`, would bring
   C code and abort on allocation failure. Division, modulo and rounding must
   match GMP's results in the C++ exactly.
10. **No `unsafe` in pathos.** `unsafe_code = "forbid"` is set for the
    workspace. See "Memory safety" below for dependencies.
11. **Crates.** `pathos-term` (term store, literals, numbers),
    `pathos-syntax` (lexer, parser, spans), `pathos-elab` (scopes,
    overloading, attributes: from syntax to terms), `pathos-check` (typing,
    matching, evaluation, proof steps) and the `pathos` binary. Parsing and
    checking cannot be separate passes, because declarations, attributes and
    overload resolution change how later input is parsed. The crates separate
    responsibilities, not phases. Adjust the boundaries if the code shows a
    better split, and say why.

## Memory safety

Ethos manages its term graph by hand and has had memory bugs as a result
(PRs #223 and #256 fixed two). pathos must not have that class of bug:

- **No `unsafe` code in pathos's crates.** The workspace forbids it; never
  relax the lint.
- **Every dependency's `unsafe` code is accounted for.** Keep
  `docs/dependencies.md` listing each dependency, direct and indirect, whether
  it contains `unsafe` code and where, and why it is acceptable. Prefer
  crates without `unsafe`. Adding a dependency that contains `unsafe`, or
  that binds C code, needs the user's agreement. Known case: `malachite-nz`
  denies `unsafe` except in its AVX2 FFT, which calls CPU intrinsics after
  checking CPU support and is used only for very large multiplications.
- **No C or C++ code**, so no GMP. That is why numbers use `malachite`, not
  `rug`.
- **Bad input never causes undefined behaviour.** It produces an error, as
  in Ethos. Panics on bad input are bugs too, even though they are memory
  safe: they lose the error message the harness compares. Stack exhaustion is
  avoided by iterative traversals (decision 8).

At every gate, check that `docs/dependencies.md` matches `Cargo.lock`, and
report any change.

## Milestones

Each gate ends with a stop for the user's review. Stopping there is
intended; everything between gates is not.

1. **Spike.** Term store, lexer, parser, and enough elaboration and checking
   for `scripts/difftest gate1` to pass: 30 small regressions, 19 accepted
   and 11 rejected by Ethos. Also a micro-benchmark that interns about
   4 million terms of realistic shape (mostly binary applications, each with
   a cached type) and reports time and peak memory. **At this gate the user
   reviews the term store before anything more is built on it.**
2. **All regressions:** `scripts/difftest tests`.
3. **The CPC signature loads:** `scripts/difftest gate3`.
4. **All proofs:** `scripts/difftest proofs`.
5. **Performance:** `scripts/difftest perf` reports time and peak memory
   within a margin the user sets at this gate. Profile before optimizing.
   The margin set at gate 5: total time no more than Ethos's; no case taking
   over 50 ms in Ethos more than 10% slower; peak memory no more than
   Ethos's on any case.
6. **Large proofs:** `scripts/difftest large`, the 43 proofs of 1 MB or more
   from cvc5's `regress1` to `regress4` (up to 453 MB), agree, and
   `scripts/difftest perf`, which includes them, stays within the gate-5
   margin.
7. **Options:** `scripts/difftest options` agrees: every regression and
   default-corpus proof under each of Ethos's eight non-default options and
   under all of them together (6,300 runs). The `--stats` options and the
   command line are gate 9.
8. **Fuzzing findings:** `scripts/difftest fuzz` reports no finding that
   still differs. The findings are mutated inputs on which pathos and Ethos
   behaved differently, kept in the harness under
   `tools/difftest/fuzz-findings/`; `docs/reviews/fuzz-1.md` sorts the first
   set by cause. Where Ethos crashes (a segmentation fault, not its normal
   abort on errors), pathos cannot match it; it must still terminate with an
   error, without a panic or a hang. Once the gate passes, add it to CI
   (it runs without the cvc5 corpus and skips the findings that need it).
9. **Command line and statistics:** `scripts/difftest cli` agrees: the
   harness's 38 command-line cases (`CLI_CASES` in `difftest.py`, inputs in
   `tools/difftest/cli/`: `--help`, `-t`, `-v`, unknown options, standard
   input, `--include=`, `--reference=`), and every regression and
   default-corpus proof under `--stats`, `--stats-all`, `--stats-compact`
   and the last two together. The statistics are compared with times and
   Ethos's term-store counters (`mkExprCount`, `newExprCount`,
   `deleteExprCount`, `symCount`, `litCount`) masked: pathos prints those
   lines with its own numbers, and must match the rest, including which
   rules and programs are listed (with Ethos's names for the programs it
   generates, such as `$eo_prog_<rule>`) and how often each ran. Rows are
   compared sorted by name. Once the gate passes, add to CI
   `scripts/difftest tests --cli --stats-option-sets`, which needs no
   corpus. Not covered: `--show-config`, which prints pathos's own name and
   version.
10. **Signature snapshots** (in place of Ethos's `plugins/cpp_compiler`,
    which builds a custom Ethos with a signature compiled in so that it is
    not parsed again; only the loading speed is wanted, not that build). A
    snapshot is the term store and symbol tables after loading a
    signature, saved to a file:
    - `pathos --write-snapshot=FILE SIG.eo` loads the signature and writes
      the snapshot, printing nothing else.
    - `pathos --snapshot=FILE [options] INPUT` loads the snapshot before
      reading the input. An include of a file the snapshot holds (same
      canonical path and content) is then skipped, as Ethos skips a file
      included twice. The snapshot records a content hash of every file it
      holds, the options that affect parsing, and pathos's version; if
      anything differs, or the file is not a valid snapshot (truncated,
      corrupt, empty, another version), pathos ignores it and parses as
      usual. Ignoring it is silent: the output must be what it would be
      without the option. Reading a snapshot is input like any other: no
      panic, no `unsafe`, no allocation sized by the file without a bound.
    - Behaviour with a snapshot is identical to parsing, including the order
      of terms, which shows in the order of some warnings and contexts:
      writing out the store and reading it back as it is keeps that order.

    The gate, `scripts/difftest snapshot`, writes a snapshot of the corpus's
    CPC signature, then compares pathos with `--snapshot` against Ethos
    without it on the regressions and the proofs under every option set
    (6,300 runs; the regressions do not include CPC, so they exercise the
    fallback), and on the proofs with a truncated, a corrupted and an empty
    snapshot. It prints the candidate's time on the proofs with and without
    the snapshot, one job at a time: the target is to save most of the
    10 ms pathos spends loading CPC, on proofs whose median is 25 ms in
    Ethos. The option names are a proposal: the Ethos developers may want
    others, so keep them in one place.
11. **eoc: the plugin interface and the first stages.** (Milestones 11 to
    13 built `pathos-eoc`, which was removed on 2026-12-03; see
    [evidence.md](evidence.md).) Ethos's compiler
    plugins (`plugins/`) run in `ethos-eoc`, which eoc's Python driver
    (`tools/eoc/driver.py`) calls once per stage. Add:
    - a `Plugin` trait with Ethos's hooks (`src/plugin.h`: include, bind,
      define, define a program, mark a constructor kind, set a literal type
      rule, evaluate, notify of assumptions and steps, echo, finalize),
      called from the same places in pathos as in Ethos;
    - a `pathos-eoc` binary with `ethos-eoc`'s command line
      (`plugins/main_eoc.cpp`: `--plugin.<name>`, `--semantics=`,
      `--smt-semantics=`, `--lean-config=`, `--no-parser`, the Ethos
      options it accepts, and its errors), reading the same environment
      variables (`ETHOS_PLUGIN_ROOT`, `ETHOS_PLUGIN_OUTPUT_DIR`) and the same
      templates from the reference source tree;
    - the stages `trim-defs` and `desugar`.

    The gate, `scripts/difftest eoc`, runs eoc's driver with `ethos-eoc` and
    with `pathos-eoc` and compares the outcome, the messages and every file
    each run leaves, byte for byte (the harness's `eoc.py`): every rule of
    the Ethos test signatures under the test semantics, and logos's CPC
    under logos's semantics (https://github.com/cvc5/logos, pinned in
    `difftest.env`; logos is what uses eoc). For this milestone,
    `scripts/difftest eoc --filter '/(trim-defs|desugar|desugar-eo)(/|$)'`
    agrees. Logos's own check, `install/install-cpc.sh --all --cached
    --check`, is the acceptance test at the end of the eoc milestones.
12. **eoc: `model-smt` and `smt-meta`.** The stages that write the
    verification conditions: `model-smt`, and `smt-meta` with
    `smt-meta-sygus`. A `vc` run needs both, so they come together.
    `scripts/difftest eoc --filter
    '/(trim-defs|desugar|desugar-eo|vc|sygus)(/|$)'` agrees. Also give
    `pathos-eoc` the fallback `ethos-eoc` has for `ETHOS_PLUGIN_ROOT` and
    `ETHOS_PLUGIN_OUTPUT_DIR` (directories compiled in), with the
    environment variables still taking precedence: eoc's driver sets
    neither, and logos runs the driver as it is (see
    `docs/reviews/m11-eoc-plugins.md`).
13. **eoc: `lean-meta`**, with the `linear_patterns` utility it uses. The
    whole `scripts/difftest eoc` gate agrees (the `lean` runs and logos's
    `lean --all` included). Then the acceptance test: logos's
    `install/install-cpc.sh --all --cached --check`, run with `pathos-eoc`
    in place of `ethos-eoc` and nothing else changed, reports both packages
    up to date. Add the eoc gate to CI (it needs no cvc5 corpus; it needs
    the reference `ethos-eoc` built, as the regressions job builds the
    reference `ethos`, and a logos checkout at `LOGOS_REV`).
14. **The evidence for replacing Ethos.** No change to what pathos does;
    this milestone writes down why the Ethos developers can trust it. The
    developers will replace Ethos with pathos if it is memory safe and does
    what Ethos does, so the documents answer exactly those two questions,
    for a reader who knows Ethos and C++ but not Rust or pathos.
    - **`docs/dependencies.md` up to date and traced.** Bring it in line
      with the current `Cargo.lock`. Then close its open question: which of
      the dependencies' `unsafe` code can pathos's calls reach? Trace it
      (by reading the call paths from the `malachite` functions pathos
      calls, helped by a tool such as `cargo geiger` if it works offline,
      or by building with the `unsafe` paths instrumented), and say for
      each crate: reached, not reached, or not known, with the evidence.
      Check whether a `malachite` feature, or a `[profile]`/`cfg` setting,
      can keep the AVX2 FFT (and so `wide`, `safe_arch`, `bytemuck`) out
      of the build, and what it costs on the `perf` gate. Do not change
      the dependencies: write the options down for the user, who signs the
      file off (its status line still says it awaits that).
    - **`docs/evidence.md`**, one page: what pathos is; the memory-safety
      statement (no `unsafe` in pathos, the workspace lint that enforces
      it, the dependencies in one paragraph with a link, no C or C++, bad
      input gives an error and never undefined behaviour, iterative
      traversals instead of recursion); and a table of every gate, with
      what it compares, the number of cases, the reference revision and
      the command that reruns it: `tests`, `proofs`, `large`, `options`,
      `cli`, `fuzz`, `snapshot`, `eoc`, logos's acceptance check, and
      `perf` with its numbers. Take the counts from runs you make for this
      milestone, not from the reviews. Then the differences from Ethos,
      summarised from `docs/ethos-differences.md` in three groups (Ethos
      crashes or reads out of bounds where pathos reports an error; output
      that differs by design; anything else), with a link for the details.
      Last, the questions for the developers: whether a snapshot is
      trusted like the signature it was made from (a crafted snapshot can
      make pathos panic after its checksum passes;
      `docs/reviews/m10-snapshots.md`), and whether to keep the
      evaluation hooks (`EvalPlugin`), which no eoc stage uses.
    - **Panics.** List every `panic!`, `unreachable!`, `expect`, `unwrap`
      and indexing that could fail on input in the non-test code, grouped
      by crate, and for each say why input cannot reach it or turn it into
      an error. Put the list in `docs/evidence.md`'s appendix or a file it
      links. Fix any that input can reach, with a test, only if the fix
      does not change output; otherwise list it.
    The gate: `scripts/full-check` (without `--quick`) and `scripts/difftest
    eoc` pass, and the two documents are complete. The reviewer runs a
    long fuzzing campaign alongside; its result goes into
    `docs/evidence.md` after the review.
15. **Every platform Ethos supports.** Ethos's CI (`.github/workflows/main.yml`
    at `REFERENCE_REV`, job `build`) builds and runs its regressions on six
    platforms, release and debug: `linux-x86_64` (`ubuntu-22.04`),
    `linux-arm64` (`ubuntu-22.04-arm`), `macOS-x86_64` (`macos-15-intel`),
    `macOS-arm64` (`macos-15`), `windows-x86_64` (`windows-latest`, MSYS2
    MINGW64) and `windows-arm64` (`windows-11-arm`, MSYS2 CLANGARM64). pathos
    has to work, and behave like Ethos, on all six. The repository is public,
    so these runners cost nothing.
    - **Build and test matrix.** A CI job over the same six runners:
      `cargo build --locked --release`, `cargo test --locked` (debug and
      release), and `scripts/unsafe-reach` where binutils are available.
      Release binaries statically linked where Ethos's are (`--static`:
      every release build), and uploaded as artifacts on pushes to `main`,
      as Ethos does. Use the native Rust toolchain per platform (MSVC or
      GNU on Windows: say which and why).
    - **Agreement with Ethos on each platform.** On each of the six, build
      the reference Ethos the way Ethos's CI does (GMP from apt, the
      Homebrew bottles it pins, or MSYS2) and run `scripts/difftest`'s
      `tests`, `cli`, `bignum` and `fuzz` gates there. The cvc5 corpora,
      `options`, `perf` and `eoc` stay on `linux-x86_64`. Where Ethos's own
      output differs by platform (how an abort is reported, path
      separators, line endings), pathos must match Ethos *on that
      platform*; record each such difference in `docs/ethos-differences.md`.
      The harness is not yours to change: it does not yet run on Windows
      (it uses `resource`, `os.wait4`, `killpg`, process sessions,
      `prlimit` and GNU time); the reviewer is porting it. Report what it
      needs, with the failing output, and work on the other platforms
      meanwhile.
    - **`unsafe` on arm64.** `docs/dependencies.md` traces x86-64 only. On
      aarch64, `malachite-nz` has no AVX2 kernels, `safe_arch` drops out and
      `wide` uses NEON intrinsics itself. Run `scripts/unsafe-reach` on both
      arm64 runners (and macOS x86-64, whose linker differs), and give
      `docs/dependencies.md` a reachability and soundness table per
      architecture, as for x86-64. `bignum` on arm64 exercises the FFT
      there. The status line goes back to awaiting Daniel's signature.
    - **Stack.** The main thread has a 1 MB stack on Windows and 8 MB on
      Linux and macOS. pathos's three remaining recursions stop at
      platform-dependent depths. Either show that on each platform they
      fail no differently from Ethos there, or run the checker on a thread
      with an explicit, large stack on every platform; say which, and
      measure the depths (the nested-include case of `docs/panics.md`).
    The gate: the matrix is green on all six platforms, the four gates agree
    with Ethos on each, `docs/dependencies.md` covers every architecture,
    and `docs/evidence.md` says which platforms are checked and how.
    The reviewer pushes branch `m15` to GitHub so that CI can run there;
    commit on `m15` and say when a run is wanted.
16. **The licence notice, and keeping up with Ethos.**
    - **LGPL.** The release binaries link `malachite` (LGPL-3.0-only)
      statically, and its crates ship no licence text. Do what Ethos does
      for GMP: add `licenses/lgpl-3.0.txt` (the FSF text; Ethos's copy is
      the same file), a paragraph in the licence notice saying that pathos
      links against `malachite`, which is under LGPL v3, and that pathos's
      source and the combined binary stay under the BSD licence (compare
      Ethos's `COPYING`), and include both in what `scripts/package` puts
      into the artifact.
    - **The drift job.** pathos matches `REFERENCE_REV`, but Ethos keeps
      changing. Add a scheduled workflow, separate from `ci.yml` and never
      blocking it, that each night builds Ethos at the current `main` of
      https://github.com/cvc5/ethos and compares pathos (at its `main`) with
      it on Linux x86-64: Ethos `main`'s own regressions (its `tests/`, not
      the harness's), the command-line cases, `bignum`, the fuzz replay, and
      the eoc gate on the test signatures with logos at its current `main`.
      Use the pinned harness, run its `difftest.py` directly where
      `scripts/difftest` insists on the pins, and change nothing pinned.
      The job's summary says which Ethos commit was compared, whether
      anything differs, and the differences (the JSON reports as
      artifacts); when Ethos `main` equals `REFERENCE_REV` it says so. It
      fails only when something differs, so a red nightly run means "Ethos
      has changed in a way pathos does not follow yet". It must also run on
      demand (`workflow_dispatch`). Document it in `README.md` and in
      `docs/evidence.md` ("Keeping up with Ethos"), including what to do
      when it is red: port the change, then move `REFERENCE_REV` (and the
      harness, if the change needs it) in a milestone of its own.
    The gate: the package contains the notices, and one on-demand run of the
    drift job is green against today's Ethos `main`. The reviewer pushes and
    starts the runs, as in milestone 15.
26. **Follow Ethos to `c7d3db90`.** (Numbered after the verus milestones
    17–25; this one is on `main`, branched from it, as milestones 1–16.)
    Ethos `main` is two commits past `REFERENCE_REV`, and the drift job
    (run 43982289023, on `c7d3db90`; its reports are the run's artifact)
    shows both:
    - **cvc5/ethos#272, "Fix open issues"** (`c7d3db90`) fixes #257–#269 and
      #271, which pathos reproduces on purpose. It differs on 23 of Ethos's
      262 `tests/` (the regressions that PR added), the same 23 under the
      `--stats` options, and 7 command-line cases (`cli/directory`,
      `cli/file-ff`, `cli/include-empty`, `cli/include-missing`,
      `cli/missing-file`, `cli/reference-missing`,
      `cli/reference-unasserted`). Read the PR's C++, not only its
      description: the messages must be Ethos's, e.g. the new
      `Wrong number of arguments when applying literal op <kind>, <n>
      arguments` warnings in place of pathos's `Too few arguments ...`
      error, and `Could not find symbol -.5`. #271 (the expression trie)
      has no counterpart in pathos, which never deletes terms; check that
      its two tests (`expr-trie-*.eo`) agree, and change nothing for it.
    - **cvc5/ethos#270, "Update eoc to emit term ordering"** (`c077a562`)
      changes `lean-meta`'s output: 160 of the 175 differing `eoc` cases
      are `lean` runs. The other 15 are `extract-arity-fail.eo` and
      `list-op-arity-fail.eo` under the other stages, i.e. #272 again.
    Update `docs/ethos-differences.md`: the rows of "Ethos behaviour that
    pathos reproduces" and "Inputs on which Ethos has undefined behaviour
    or crashes" that these commits fix go (or say what remains, where a
    fix covers only part of a row), and "Reported to Ethos" says they were
    fixed by #272. Keep `docs/evidence.md`'s figures as they are for
    `9217112f` unless a gate is rerun.

    Do not touch `difftest.env` (the reviewer moves `REFERENCE_REV` and
    `HARNESS_COMMIT` on the branch when the drift job agrees, and updates
    the harness's accepted fuzzing findings for the fixed issues), and do
    not touch the verus branch. The Verus work is paused (see
    `docs/verus-semantics-scope.md` on that branch, "Status: paused"):
    `main` is not merged into it, and this milestone needs no follow-up
    there. Three of the fixes change code the proofs cover (#257 in
    `eval.rs`, #269 in `typing.rs`, #258 in `build.rs`); still say in the
    report which functions changed, for whoever resumes it.

    The gate: an on-demand run of the drift job on the branch is green
    against `c7d3db90` (all five comparisons agree, and `fuzz` has none
    still differing other than accepted ones), and, after the reviewer
    moves the pins, `scripts/full-check` and `scripts/difftest eoc` agree
    on CI. The reviewer pushes and starts the runs.
27. **`pathos` for CPC: pathos's front end feeding the compiled checker.**
    On `main`, after milestone 26.

    *Where this is going.* The project now has two checkers. `pathos-eo` is
    today's pathos: any Eunoia signature, interpreted. `pathos` checks CPC
    only, with a checker compiled from CPC by Ethos's `rust-meta` stage
    (cvc5/ethos#274, open, by the author of Ethos and logos), which mirrors
    logos's checker function by function. The plan, outside this
    milestone, is to prove with Charon/Aeneas that this compiled checker
    computes what logos's does, so that logos's soundness theorem applies
    to `pathos`. The front end (lexer, parser, elaborator) is shared and
    stays unverified, as logos's parser is. This milestone builds the
    unverified binary and measures it; nothing here is proved.

    - **The rename is done** (commit `55796db`, by the reviewer): the
      binary and its crate are `pathos-eo` (`crates/pathos-eo`). The other
      crates and the repository keep their names; `pathos-check` too,
      since the shared front end (`pathos-elab`) depends on it. The new
      binary of this milestone takes the name `pathos`.
    - **The compiled checker.** Build `ethos-eoc` from cvc5/ethos#274 at
      `2f7d6bbb` and generate the crate (`pathos-compiled-checker`) from
      logos's CPC at `LOGOS_REV` (`install/defs/Cpc.cached.eo`, with
      `Cpc.eos` and `smt.eos` as `--semantics` and `--smt-semantics`), as
      the PR's `plugins/rust_meta/README.md` says. Add it to the repository
      as `generated/cpc-checker/`, outside `crates/`: its generated
      `Cargo.toml` declares a workspace of its own, and the root workspace
      takes everything under `crates/*`. It is generated code that is never
      edited by hand, and the only part meant to be proved later, with a
      script that
      regenerates it (`scripts/generate-cpc`) and a note of what it was
      generated from (Ethos commit, logos revision). Its dependencies are
      the `malachite` versions pathos already pins; add no other.
    - **The adapter and the `pathos` binary.** A new crate,
      `crates/pathos` (package and binary `pathos`, the name the rename
      freed), depending on the shared crates and on
      `generated/cpc-checker` as a path dependency. It loads CPC through `pathos-elab` (a snapshot, so that
      loading costs little), reads the proof with the shared front end, and
      instead of checking steps with the interpreter builds, in the
      compiled checker's `Store`, the assumption list and the command list
      (`step`, `assume-push`, `step-pop`, premises as indices), then calls
      `check_proof` once. It prints `correct`, `incorrect` or `incomplete`
      and exits 0, 1 or 2, as logos does. The terms it builds must be the
      ones logos's parser builds from the same file: constants,
      literals (canonicalized as logos does), operators, binders,
      datatypes, `define` and `let`, and the numbering of premises. Read
      logos's parser (`Cpc/Parser.lean`, `Logos/Parser/`) for each. Where
      logos rejects an input (for example `lambda` or the `trust` rule
      today), say what `pathos` does and why.
    - **Comparison with logos.** A script, `scripts/compare-logos`, that
      runs `pathos` and logos (built at `LOGOS_REV`) on the 400 proofs and
      the 43 large ones and lists every proof where the verdicts differ.
      Every run of every binary is under a memory cap
      (`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`)
      and a time limit.
    - **Performance.** On the same proofs, the time and peak memory of
      `pathos`, `pathos-eo`, `pathos-eo --snapshot`, Ethos and logos, one
      process at a time on an idle machine, under the same cap. Report the
      totals and every proof where `pathos` is much slower than `pathos-eo`.
      We expect some: reading the generated code, it seems to cache neither
      types nor program results, and logos blows up on proofs whose terms
      share subterms heavily (`regress1__auflia__bug330`,
      `regress1__bvdiv2`, among others). Say whether that is the cause, and
      what caching would fix it, without adding it in this milestone.

    Out of scope: any change to the generated code or to cvc5/ethos#274
    (report what the adapter needs from it instead), caches, Charon/Aeneas,
    proofs.

    The gate: every existing gate agrees under the new names; `pathos`
    gives logos's verdict on every proof logos reads, or each difference is
    explained; `pathos` never says `correct` where Ethos does not; the
    performance table is in the report. Since cvc5/ethos#274 is still open,
    keep the adapter to the interface the PR's README documents, and say in
    the report what would break if the PR changed. The reviewer pushes and
    starts the runs.
28. **The compiled checker in Aeneas's subset, measured.** On `main`,
    branched from it, after milestone 30. The author of cvc5/ethos#274
    knows about this work. The baseline is `pathos` at the pin of
    `generated/cpc-checker` (Ethos `b8d65127`, logos `a3232131`), whose
    measurements are in `docs/pathos-cpc.md`.

    *Why.* The plan is to prove with Charon/Aeneas that the compiled
    checker computes what logos's checker computes. Aeneas translates only
    a subset of Rust, so the code that is proved may have to differ from
    today's generated checker, and could be slower. This milestone finds
    out, before any proof is written. Nothing in it is proved.

    - **What Charon/Aeneas reject.** Install Charon and Aeneas in a place of
      your own (not the harness's `work/` directory), pin their versions,
      and note which Lean version Aeneas's library needs against logos's
      `lean-toolchain` (an earlier test found v4.36.0-rc2 against 4.34.0).
      Run them on `generated/cpc-checker` and list everything they reject,
      by file and construct. Known from that test, at Charon `454586e9`:
      Charon ran out of memory on the whole crate at 12 and 32 GB; it
      panics on the `(|| { … })()` wrapper around each generated function
      body, and on `Constructor::from_name`'s 1,055-arm string match.
      Find out whether the memory comes from the size of `generated.rs`
      (one function is 14,782 lines) or from something else, e.g. by
      running Charon on a small signature through the same generator.
    - **The rewrite.** Change the compiled checker until Charon and Aeneas
      translate all of it to Lean without errors:
      - the generated code and the runtime, both through the generator
        (the runtime is `plugins/rust_meta/runtime` in Ethos), never by
        editing `generated/cpc-checker`. Work in a clone of the reviewer's
        Ethos fork of your own (not the reviewer's checkout), on a branch
        `m28-aeneas` from Ethos `main`, and regenerate with
        `scripts/generate-cpc --ethos <your clone> --rev <commit>`. The
        reviewer pushes the branch and offers the changes upstream. If
        cvc5/ethos#276 (the checker's stack) is merged by then, start from
        a `main` that has it;
      - in the runtime: whatever they reject, e.g. explicit loops in place
        of iterators and closures, and `std::collections::HashMap` (the
        intern table) replaced by a table of our own over `Vec`. The
        caches of types and program results are already tables over `Vec`;
        keep them, in the subset, since they are part of what would be
        proved;
      - big numbers: keep `malachite`, behind a small set of functions
        that Aeneas treats as external (their behaviour would be stated as
        axioms in Lean). List those functions in the report: they are what
        the eventual theorem would trust.
    - **The panic audit of the runtime: postponed** (Daniel, 2026-11-18).
      Not needed for the verification goal: in the Lean that Aeneas
      writes, every possible panic is an explicit failure the proofs must
      rule out, which is stronger than an audit by hand. It is a later
      milestone, for the claim that the binary does not crash independent
      of a proof, once the runtime and the generated shapes stop changing.
      The "pathos (the CPC checker)" section of `docs/panics.md` stays as
      it is, checked against its own commit.
    - **Two items from milestone 30.** The adapter converts an application
      with n arguments in quadratic time (80,000 arguments: 10.6 s): make
      it linear, with a test, and update its Resource row in the "pathos
      (the CPC checker)" section. And correct two rows of the `cd5face`
      audit that milestone 30 found inaccurate: `pathos-term`'s
      `bitvec.rs:17` (a negative value reduced modulo 2^size allocates
      `size` bits, e.g. 512 MiB for `eo::to_bin 4294967295 -1`: a Resource
      row, not Safe), and the radix range of malachite's conversion
      (2..=62, not 2..=36; callers pass 2, 10 and 16 only). Milestone 30's
      unfinished audit of the generated runtime (`target/audit/` in its
      checkout) is a starting point for the later audit, not a result.
    - **Stitching the Lean: postponed** to the proof milestone (2026-11-18).
      The checker is translated in parts (modules by the call graph, each
      calling only earlier ones), and each part's Lean file repeats the
      runtime and states the other parts it calls as axioms. Each file is
      built as it is, one by one, against Aeneas's library; joining them
      into one development is left to the milestone that writes proofs.
    - **The measurement.** Time and peak memory of the rewritten checker
      against the baseline, `pathos-eo` (with and without a snapshot) and
      logos, on the 400 safe proofs and the 41 large safe ones, one process
      at a time on an idle machine, every run under the memory cap
      (`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`;
      Charon and Aeneas themselves may need more: raise it deliberately,
      to at most 16G, and say so) and a time limit. The verdicts must not
      change.

    Out of scope: proofs; changes upstream (the reviewer offers them);
    proving big numbers of our own.

    The gate: Charon and Aeneas translate the whole compiled checker without
    errors (the generated Lean is part of the report, not of the
    repository); `pathos` gives the same verdicts as at the baseline; the
    table compares it with the baseline, and the report says where any
    slowdown comes from. The reviewer pushes and starts the runs.
29. **Follow Ethos to `b8d65127`.** On `main`, branched from it, after the
    move of `generated/cpc-checker`'s pin to `b8d65127`. Like milestone 26.
    Ethos `main` is two commits past `REFERENCE_REV`: cvc5/ethos#274
    (`e1541101`, the rust-meta stage, which `pathos` already uses and which
    changes nothing `pathos-eo` compares) and **cvc5/ethos#275, "Fix
    discrepancies between emitted EO compilation and ethos binary"**
    (`b8d65127`, fixes cvc5/ethos#273). The drift job (run 44222704085, on
    `b8d65127`; its reports are the run's artifact) shows what #275
    changes:
    - **The evaluator** (`src/literal.cpp`, `src/type_checker.cpp`).
      `tests/eval-issue-273.eo`, the PR's new regression, differs, alone
      and under the 5 `--stats` options; Ethos's other 262 `tests/`, the
      command-line cases, `bignum` and the fuzz replay all agree. Three
      changes:
      - `eo::extract` on a binary: a lower index equal to the width now
        gives the empty bit-vector (it was `i1 > width`, now
        `i1 >= width`), and an upper index equal to the width is cut to
        the last bit, as for strings.
      - `eo::gt` on two binaries of different widths no longer evaluates.
      - The list operators (`eo::list_find`, `eo::list_len`,
        `eo::list_erase`, `eo::cons`, …) no longer evaluate when an
        argument still contains an operator or program that failed to
        evaluate (`isEvaluatable()` in the C++).
    - **eoc's desugaring stage** (`plugins/desugar/desugar.cpp`,
      `eo_desugar.eo`, `eo_desugar_native.eo`, `natives.eos`). 39 of the
      1,079 `eoc` cases differ, in 8 test signatures:
      - The stage now rejects what the semantics do not model, with
        `EO_FATAL`: operators declared `:left-assoc-nil` or
        `:left-assoc-non-singleton-nil`, and type rules for `<decimal>`
        and `<hexadecimal>` literals (`setLiteralTypeRule`). Ethos stops
        with e.g. `Desugar: the operator and is declared :left-assoc-nil,
        which is not supported, …`, where `pathos-eoc` goes on
        (`rare-example.eo`, `list-non-singleton-left.eo`,
        `or-list-null-term.eo`, `substitution.eo`,
        `substitution-binary-only.eo`, `typeof.eo`).
      - The generated definitions change (`trim_gen.eo` for
        `arith-eval.eo` and `mixed-arith.eo`): the desugared semantics now
        model the evaluator changes above.
    Read the PR's C++ and `.eo` changes, not only its description, and
    port them all, messages included. Update `docs/ethos-differences.md`
    where a row is affected, and keep `docs/evidence.md`'s figures unless a
    gate is rerun. The changes are in code the paused Verus proofs cover
    (the evaluator): say in the report which functions changed, for
    whoever resumes it, and do not touch the verus branch.

    Do not touch `difftest.env` (the reviewer moves `REFERENCE_REV` to
    `b8d65127`; `HARNESS_COMMIT` stays, since the fuzz replay has nothing
    still differing and nothing new to accept). Nothing changes for
    `pathos` and `generated/cpc-checker`: the crate generated from
    `b8d65127` is the one from `e1541101`, byte for byte.

    The gate: an on-demand run of the drift job on the branch is green
    against `b8d65127` (all five comparisons agree), and, after the
    reviewer moves the pin, `scripts/full-check` and `scripts/difftest eoc`
    agree on CI. The reviewer pushes and starts the runs.

30. **The panic audit of `pathos`.** On `main`, branched from it.
    `docs/panics.md` lists every place that can panic at commit `cd5face`
    (milestone 14), with that commit's line numbers. `crates/pathos`, the
    CPC front end and adapter that read untrusted proofs, came later and
    was never audited. The other crates changed less since, and
    differential testing and fuzzing check them on every push; this
    milestone leaves their audit as it is.

    - **Scope.** `crates/pathos`, outside `#[cfg(test)]` and `tests/`, for
      everything "What was looked for" lists. Not `generated/cpc-checker`:
      milestone 28 rewrites its runtime and audits the result.
    - **Where it goes.** A new section of `docs/panics.md`, "pathos (the
      CPC checker)", with its own `Result` table, whose line numbers are
      those of the commit this milestone branches from, named at its top.
      Each row reads the site back to where input enters, as "How" says,
      and gives the invariant with the line that establishes it. Say in the
      file's header that the rest is the audit of `cd5face` and this
      section the audit of the new commit.
    - **One convention per section.** Milestone 29 changed the `lit.rs` and
      `desugar.rs` rows to newer line numbers. Put them back to `cd5face`'s
      and keep what milestone 29 changed as a note in the row, as milestone
      26 did.
    - **Keeping it true.** Add `scripts/check-panics`: for every row of the
      new section, check that the cited file and line exist at the commit
      it names and contain the construct the row names (the text in its
      second column), and report the rows that do not. Run it in CI's
      `rust` job against that commit (`git show <commit>:<path>`), so a
      later change to the code does not make CI red.
    - **Runs.** For `pathos`: the safe corpus mutated with `fuzz.py`'s
      mutations, the deep-term proofs (an `or` nested 30,000 deep, and the
      two large proofs that need depth 9,381 and 11,493), and malformed
      include and snapshot cases if `pathos` reads any. Every run under the
      memory cap.
    - **Fixes.** A site that input reaches is a bug: fix it in `crates/pathos`
      with a regression test.

    Out of scope: re-auditing the other crates; the verus branch;
    `generated/cpc-checker` (milestone 28); dependencies
    (`docs/dependencies.md` covers them).

    The gate: the new section audits every site of `crates/pathos` at the
    named commit, `scripts/check-panics` passes on it, the
    `cd5face` rows are back to one convention, and any fix comes with a
    test. CI is green. The reviewer pushes and starts the runs.

31. **The proof: setup and a pilot.** On `main`, branched from it (`m31`).
    The goal is a theorem that carries logos's soundness over to `pathos`:
    if the Lean that Aeneas writes for the compiled checker returns
    `Correct` on handles that denote `assums` and `cmds`, then
    `logos_verdict assums cmds = Verdict.correct`, so that
    `correct___logos_verdict` (logos, `Cpc/ApiCorrect.lean`) gives that the
    assumptions are unsatisfiable. Like logos's theorem, it leaves the
    reading of the proof (here `crates/pathos`'s front end and adapter)
    unproved. This milestone builds what that proof needs and proves a few
    pieces of it, to find out what the whole costs. Decisions (Daniel,
    2026-11-18): the proofs live in pathos; logos is changed only in our
    fork, `daniel-larraz/logos`; the pilot is on `CpcMini` if that can be
    done (first step).

    - **CpcMini or CPC.** `CpcMini` is logos's cut-down calculus with its
      own correctness proof (`CpcMini/Proofs/Checker.lean`), much faster
      to build than `Cpc`. Find out whether its Eunoia signature exists
      (in logos, its history or its scripts) so that `rust-meta` can
      compile a checker for it, and whether that checker and logos's
      `CpcMini` functions correspond the way CPC's do (`functions.tsv`).
      Report before going on; if it cannot be done, the pilot is on CPC.
    - **One Lean project.** `proofs/` in pathos, a Lake project of its own,
      outside the Rust workspace and CI to begin with. It requires logos
      (our fork, on a branch of its own) and Aeneas's Lean library at one
      Lean version: move both to `v4.36.0` (the stable release; Aeneas's
      library is at `v4.36.0-rc2` with its Mathlib), and say what had to
      change in each and how long logos's verification build takes there.
      Pin every commit (logos, Aeneas, Charon, Mathlib) as `difftest.env`
      pins Ethos.
    - **Stitching.** A script that makes one development of the per-module
      Lean files of `scripts/aeneas-translate`: the runtime once, each
      module importing the earlier ones in place of their axioms. It
      builds, under the memory cap.
    - **What is trusted, stated.** Lean axioms for the functions of
      `num.rs` that say what each computes on `Int` and `Rat` (Mathlib or
      core), and for the four functions of `front.rs`. One file, listed in
      the report: it is what the theorem would trust beyond logos.
    - **The store.** A relation from handles to logos's `Term`s (and native
      fields), and its invariant: the table of terms finds a term by its
      data, so equal terms have equal handles and equal handles stand for
      equal terms. Prove that `construct`/`apply`/interning preserve it.
      Both directions matter: the generated code chooses a case by
      comparing handles.
    - **A few programs.** Prove, against logos's definitions, about four
      generated programs of different shapes: one not recursive; one
      recursive and cached (the cache's invariant: an entry is the
      program's result); one compiled to a loop (`-loops-to-rec`); one with
      a nonlinear pattern. Not the whole checker.
    - **The report.** How mechanical the program proofs are, and whether
      the generator could write each function's lemma and its proof (the
      way it writes `functions.tsv`); what is still missing for the
      theorem above; an estimate of the work for the whole checker.

    Out of scope: the whole checker; changes to the Rust code beyond what
    a proof shows to be needed (any goes through the generator or runtime
    on `m28-aeneas`'s successor, as in milestone 28); changes upstream to
    logos or Aeneas (the reviewer offers them); a proof of the front end.

    The gate: `proofs/` builds from a clean checkout with the pinned
    versions; the stitched development builds; the store invariant and the
    pilot programs are proved with no `sorry` and no axioms beyond the
    trusted file; the report. The reviewer pushes and starts the runs.

32. **The CPC theorem.** On `main`, branched from it (`m32`), after
    milestone 31 is merged. The theorem: on a 64-bit platform
    (`Platform64`), if the Lean that Aeneas writes for
    `generated/cpc-checker` returns `Verdict::Correct` from `check_proof`
    on a store with the invariant and handles that stand for `assums` and
    `cmds`, then `logos_verdict assums cmds = Verdict.correct`; composed
    with `correct___logos_verdict` (logos, `Cpc/ApiCorrect.lean`), the
    assumptions are unsatisfiable. It rests only on the axioms of
    `proofs/axioms-allowed.txt`, and, beyond Lean, on Charon, Aeneas and
    rustc translating and compiling faithfully. The front end stays
    outside, as logos's parser does. Milestone 31's report
    (`docs/proofs.md`) is the starting point: what is proved, what is
    missing, the estimate.

    The work is too large for one gate, so it has **five stages, each with
    a gate of its own**. Report at each and wait for the reviewer before
    starting the next; the order of the later stages may change with what
    the earlier ones find.

    - **Stage 1: logos's CPC proofs at Lean `v4.36.0`.** Milestone 31
      found that `Cpc.ApiCorrect` does not build under 8 GiB at `v4.36.0`,
      even one module at a time. Find the module (or modules); build them
      at logos's own `v4.34.0` with the same settings and compare memory;
      find out whether logos's `-j1` is the cause, as it was for the
      generated code. A cap above 8 GiB is allowed here, deliberately, up
      to 16 GiB, and said so. If a source change to logos is needed, make
      it on a branch of our fork and say what; the reviewer offers it
      upstream. Gate: `Cpc.ApiCorrect` builds within `proofs/` at the
      pinned versions, with its time and peak.
    - **Stage 2: generated proofs, on all of CpcMini.** The generator
      (`rust_meta` in Ethos; branch `m32-proofs` of the fork, from
      `m28-aeneas`; since cvc5/ethos#280 merged, on Ethos main `b02afbe6`.
      Since cvc5/ethos#289, Ethos main `bde41a79` writes a trace of the
      generated code instead, and pathos's `scripts/proofgen` writes the
      proofs from it)
      writes, beside the crate, a Lean file with a specification and a
      proof for every function it generates: each case function (its
      answer when the pattern matches and when it does not), each body
      ("the first case that matches"), each loop (one induction), each
      recursive group (one induction, a statement per function) and each
      cached program (the cache lemmas, and the program's meaning in the
      cache's table). It also writes the Lean tables the proofs need:
      `NATIVE_TEXTS`, the cache's meanings, `Rep` for every constructor of
      the signature. Write first, by hand in `proofs/`, the tactic that does
      the step after a store operation (milestone 31's six to ten repeated
      lines), so the generated proofs are short. `scripts/generate-cpc`
      copies the Lean file with the crate; it is never edited by hand.
      Then prove CpcMini's theorem end to end: `check_refutation` returning
      `true` gives `__eo_checker_is_refutation F pf = true`, composed with
      CpcMini's `correct___eo_is_refutation`. Gate: that theorem, with no
      `sorry`, every one of CpcMini's 76 functions that logos defines
      proved by generated proofs; the time to elaborate them; how many
      needed a person, and why. (The other six of the 82,
      `$eo_dt_constructors`, `$eo_dt_selectors` and the four they call,
      are compiled for the runtime's `eo::dt_constructors` and
      `eo::dt_selectors`, which no CpcMini program uses; CpcMini's logos
      has no function for them, and they are not counted. Daniel,
      2026-11-19. This is CpcMini's alone: the CPC's logos defines all
      six, and they are proved there like any other program.)
      The runtime lemmas these proofs need are written by hand in stage 2,
      when they are first needed, in their own files under
      `proofs/PathosProofs/Runtime/`; the gate lists them with their
      lengths. Stage 3 is what remains.
    - **Stage 3: the rest of the runtime, by hand.** What milestone 31's
      report lists as not proved: the other embeddings of `construct` and
      `destruct`, the builtin operators of `lit.rs` (arithmetic, strings,
      bit-vectors, over the trusted numbers, against logos's natives), the
      list operators, `state_nth`, term comparison and its order, the type
      caches, `native_literal`'s specification (in `Trusted.lean`, against
      the generated table), and `Rep` for all of `Eo.Term` and the other
      embedded types. Gate: each with its theorem; the trusted file grown
      only by what is listed and said why.
    - **Stage 4: logos's side.** The `norm` formulation of milestone 31's
      finding: for every logos function the checker calls, that it gives
      the same result, up to `norm`, on a term and on its `norm`. Generate
      these where they are trivial (every pattern that looks under an
      application sends `Stuck` there to `Stuck`) and prove the rest by
      hand. Answer whether logos builds a stuck argument under an
      application from inputs without one. Where a function does not
      respect `norm`, stop and report: the Rust and logos differ there,
      and which one changes is a decision for Daniel and the logos
      developers. Gate: every lemma, or the list of the exceptions with a
      proof or an example for each.
    - **Stage 5: CPC.** The generated proofs for all of CPC's 1,086
      programs, on the stitched Lean of its 13 parts (generated by
      `scripts/proofs-build --translate`, not committed); the translation
      checks of `check_proof` against logos's `ApiChecks`; the top
      theorem. Measure the build of everything (time, peak; under 8 GiB
      if it can be done, otherwise say what needs more). Gate: the
      theorem, `scripts/proofs-axioms` passing on it, and
      `scripts/proofs-build` from a clean checkout.

    Throughout: every change to the Rust code goes through the generator
    or the runtime in Ethos, as in milestone 28, and is measured (the 400
    and the large proofs, before and after); the verdicts must not change.
    `docs/proofs.md` is kept up to date at each stage, with the trust as
    `proofs/axioms-allowed.txt` states it. Lean builds under the memory
    cap, one at a time, except where stage 1 raises it.

    Out of scope: a proof of the front end (`crates/pathos`'s reading of
    the proof and its adapter); a proof of the numbers of `malachite`
    (they stay trusted); changes upstream (the reviewer offers them);
    putting the Lean build into CI (later, once its time is known).

    The reviewer pushes and starts the runs at every stage.

At every gate, also run `cargo test` and `cargo clippy --all-targets` and
report their results.

## Out of scope until the gates pass

- Changes to what Ethos accepts or rejects, including fixes to Ethos bugs.
  Note them in `docs/ethos-differences.md` instead.
- Speed-ups that could change behaviour, such as compiling program cases
  into decision trees or caching evaluations across calls.
- Plugins and the eoc compiler, except as milestones 10 to 13 describe.
