> **Historical** (moved here 2026-12-03). The case for replacing Ethos, written for the Ethos developers; pathos no longer aims to replace Ethos. Its two sections on keeping up with Ethos and logos are maintained in [maintaining.md](../maintaining.md); the rest is the record of what was measured. See the [README](../../README.md) and [trust.md](../trust.md) for what pathos is now.

# pathos: the evidence for replacing Ethos

**2026-12-03: `pathos-eoc` removed.** pathos no longer aims to replace
Ethos: it is now a verified proof checker for CPC (`pathos`). `pathos-eoc`,
the Rust port of `ethos-eoc` and its compiler stages, was not part of that
verified pipeline (`scripts/generate-cpc` compiles the checker with
Ethos's own `ethos-eoc`, and `pathos-eoc` had no `rust-meta` stage), so it
was removed with its `eoc` gate, its CI job, its part of the nightly drift
job and its pins (`EOC_REFERENCE_REV`, `EOC_LOGOS_REV`). What this page
says about `pathos-eoc` and the `eoc` gate is the record of what was
measured before then.

For the Ethos developers. pathos is a reimplementation of the Ethos proof
checker in Rust: the `ethos` binary as `pathos-eo`, and `ethos-eoc` with its
seven compiler stages as `pathos-eoc`. It is meant to replace the C++ if two
things hold: it is memory safe, and it does what Ethos does. This page says
what backs each claim and how to check it. The reference is Ethos
`6a4c7d13` (cvc5/ethos `main`, 2026-12-03), built in release mode. The gate
figures below the table were measured at `bde41a79` (2026-11-23); its
checker (`src/`) is that of `e51f527c`, and what changed from there to
`bde41a79` are the compiler stages (#282, #286, #289), which `pathos-eoc`
mirrors, and `rust-meta` (#280, #287), which pathos does not reimplement.
From `bde41a79` to `6a4c7d13` the checker changed in six places, which
pathos follows (`docs/ethos-differences.md`): #284, #292, #296, #297,
#278 and #301. The other
figures on this page were
measured against `9217112f`, four commits earlier, unless a section says
otherwise; those commits fix the bugs pathos used to reproduce, change
`lean-meta`'s output, add the `rust-meta` stage, and change three corners
of the evaluator (`eo::extract` and `eo::gt` on bit-vectors, list operators
on arguments that did not evaluate) and what the desugaring stage accepts,
not anything the figures measure.

## Memory safety

- **No `unsafe` code in pathos.** In Rust, code that can break memory
  safety (raw pointers, unchecked indexing, calls into C) has to be marked
  `unsafe`; everything else is checked by the compiler or at run time.
  pathos's six crates contain none, and the workspace sets the compiler
  lint `unsafe_code = "forbid"` (`Cargo.toml`), which turns any `unsafe`
  block into a compile error and cannot be switched off from inside a
  crate. `cargo clippy` with warnings as errors runs in CI.
- **No C or C++.** No GMP: numbers use `malachite`, a Rust library. Nothing
  is linked but the Rust standard library and the C library under it.
- **Dependencies.** The twelve crates pathos depends on are all `malachite`
  and what it needs. Nine contain `unsafe` code. Five of those contribute
  no instruction to the binaries. The `unsafe` code that is in the binaries
  (17 lines of vector arithmetic in four crates on x86-64, 19 on macOS; 10
  or 11 lines of one crate on arm64) lies behind `malachite`'s
  FFT multiplication, which runs only for numbers of about 25,000 bits or
  more: an input can reach it, and of the gates below only `bignum`, which
  is there for it, does.
  What could go wrong there is a wrong product, not a memory error, and
  the `bignum` cases check the products on every platform. The versions are pinned.
  [dependencies.md](../dependencies.md) has the trace, how to rerun it
  (`scripts/unsafe-reach`), why each reachable `unsafe` line is sound, and
  the build options that were considered.
- **Bad input gives an error, never undefined behaviour.** Where Ethos reads
  past the end of a vector or crashes (the first group of differences
  below), pathos reports an error. Indexing is bounds-checked: the worst a
  mistake in pathos can do is stop the program with a message (a "panic").
  [panics.md](../panics.md) goes through all 366 places that could panic and
  says why input does not reach each; the ones a signature or proof did
  reach were found by that review and fixed. A section of its own does the
  same for the 67 places of `pathos`, the checker for CPC, at a later
  commit (seven were reached and are fixed); the generated checker it calls
  is not covered.
- **Iteration instead of recursion.** Parsing, typing a term, evaluating
  programs, matching and printing use explicit stacks, so a term a million
  levels deep, or a program a million calls deep, does not overflow the
  stack. Three recursions that Ethos also has remain, over chains of
  declarations and nested includes. pathos runs the checker on a thread
  with a 64 MiB stack on every platform, and gets 4 to 50 times deeper
  than Ethos before it stops (on Windows, where Ethos's stack is smallest,
  about 40,000 chained declarations against about 1,000).
- **Terms are never freed.** A term is a 32-bit index into a table that
  only grows, so there is no reference counting and no freed term to use
  by mistake, the class of bug PRs #223 and #256 fixed in Ethos. On the
  largest proof (453 MB) pathos peaks at 3.7 GiB where Ethos peaks at
  24.3 GiB.

## Same behaviour as Ethos

Every gate runs both binaries on the same inputs and compares what they do:
the outcome (correct, incomplete, error), the error text with its position
(without Ethos's `Fatal failure within` line), and standard output. The
harness is `tools/difftest` in `daniel-larraz/ethos` at `500f12f`; its
README says exactly what is compared. `scripts/difftest <gate>` builds
pathos and runs it; `scripts/full-check` runs all of them. The counts are
from runs on 2026-11-14 on Linux x86-64, on the source of commit `69f7ece`.
All cases agree in every gate.
"[Platforms](#platforms)" has the gates that also run on the other five.

| Gate | What both binaries are run on | Cases | Result | Rerun |
| --- | --- | --- | --- | --- |
| `tests` | Ethos's regressions (`tests/*.eo`, `*.smt2`) | 230 (188 correct, 42 errors) | all agree | `scripts/difftest tests` |
| `proofs` | cvc5 proofs from 29 areas of cvc5's regressions (cvc5 `2107a003`), each with the full CPC signature | 400 (394 correct, 6 incomplete) | all agree | `scripts/difftest proofs` |
| `large` | The cvc5 proofs of 1 MB or more from `regress1` to `regress4`, up to 453 MB | 43 (37 correct, 4 incomplete, 2 errors) | all agree | `scripts/difftest large` |
| `options` | Regressions and proofs under each of Ethos's eight non-default options, all of them together, and none | 6,300 | all agree | `scripts/difftest options` |
| `cli` | 42 command-line cases (`--help`, `-t`, `-v`, unknown options, standard input, `--include=`, `--reference=`, the byte `0xFF` and bytes above 127 in a file and on standard input), and regressions and proofs under `--stats`, `--stats-all`, `--stats-compact` | 3,192 | all agree (times and term-store counters masked) | `scripts/difftest cli` |
| `bignum` | Generated files of `eo::add`, `mul`, `pow`, division, conversions and the bit-vector operations on operands from 64 bits to a million bits, with each expected value computed independently (Python's integers and fractions). Each file ends with one wrong expectation on purpose, so both checkers print a value of up to 600,000 digits in full | 7 (each stops at its deliberate last line, in both) | all agree, byte for byte; Ethos agrees with every computed value | `scripts/difftest bignum` |
| `fuzz` | The groups of inputs on which two fuzzing runs of mutated regressions and proofs found the two to differ (41 from a first run, 12 from the 24-hour campaign below) | 53 | 37 fixed, 14 accepted differences, 2 Ethos crashes; none still differs | `scripts/difftest fuzz` |
| `snapshot` | Regressions and proofs under every option set, pathos starting from a snapshot of CPC; and the proofs with a truncated, a corrupted and an empty snapshot | 6,300 + 3 × 400 | all agree | `scripts/difftest snapshot` |
| `eoc` | eoc's driver with `ethos-eoc` and with `pathos-eoc`: every stage on every rule of the test signatures and of logos's CPC (logos `bdcbd95f`), and logos's `lean --all`; every file written is compared | 3,551 (3,309 ok, 242 errors; 2026-11-23, at `bde41a79`) | all agree | `scripts/difftest eoc` |
| logos's acceptance check | `install/install-cpc.sh --all --cached --check` in logos, with `pathos-eoc` in place of `ethos-eoc` | Cpc, CpcMini | "Up to date with the cached signature", exit 0 | commands in [reviews/m13-eoc-lean.md](reviews/m13-eoc-lean.md) |
| `perf` | Regressions, proofs and large proofs, one job at a time, Ethos rerun | 673 | all agree; see below | `scripts/difftest perf` |

**At the reference `bde41a79`** (2026-11-23, Linux x86-64, branch
`reference-bde41a79`), with the reference results rebuilt:
- `tests` 230, `proofs` 400, `large` 43 (Ethos rerun on every proof),
  `cli` 3,192, `snapshot` 6,300 + 3 × 400 and `bignum` 7 cases all agree;
- `fuzz` has no finding that still differs (50 fixed, 1 accepted
  difference, 2 Ethos crashes not compared);
- `eoc` agrees on all 3,551 cases, with logos `bdcbd95f`;
- `options` and `perf` were not rerun; their figures are those above.

Also green: 98 unit and end-to-end tests (`cargo test`, debug and release),
and CI on every push, which runs the gates that need neither the cvc5
corpus nor much time (`tests`, `fuzz`, the `--stats` part of `cli`, and
1,055 of the `eoc` cases).

**Performance** (`perf`, 2026-11-16, Linux x86-64, commit `e3823e0`, an
otherwise idle machine: Intel Core Ultra 7 255HX, 20 cores, 64 GB). Over
the 629 cases both accept, Ethos takes 628.5 s and pathos 274.8 s (44%):
the 41 large proofs 612.7 s and 265.9 s (43%), the 400 proofs 15.5 s and
8.6 s (55%), the regressions 0.32 s and 0.25 s (78%). Of the 85 cases that
take Ethos over 50 ms, none is slower in pathos; the least favourable
takes 74% of Ethos's time. Sixteen regressions of about 1.3 ms are slower
in pathos by 0.1 to 0.3 ms, its start-up cost. pathos uses less memory
than Ethos on all 673 cases; the peaks, both on `regress3/hole10`, are
3.7 GiB and 24.3 GiB (earlier versions of this page said 3.8 GB and
24.9 GB, which were MiB counts divided by 1,000). A second run the same
day gave 43%, and every run since 2026-11-14 has given 41% to 44%. A
snapshot of CPC (pathos only) brings the 400 proofs from 19.1 s to 11.1 s
(measured at milestone 14). The checker's own thread, new in milestone
15, costs 0.17 ms a run.

**A fuzzing campaign** of mutated inputs (seed 3, 24 hours ending
2026-11-15, each run limited to 10 s and 4 GiB) made 22,236,159 runs:
22,226,677 agree, 1,203 run out of time or memory in both, and 8,279
differ, in 13 groups. Only one group was a difference to fix in pathos:
how a type error is reported after a `:let-binder` whose list constructor
is malformed (fixed in milestone 14). One group ran out of memory in
both, which the harness of the time did not recognise in Ethos. Eight are
the first kind below, where Ethos reads past the end of an operator's
arguments, one is an
Ethos abort on a malformed string literal (on which the binary the
campaign ran, from before milestone 14, panicked; pathos now gives a
parse error), one is Ethos's segmentation fault, and one is a term
Ethos forgets (the third kind below). The campaign ran a binary frozen
when it started, so the groups were replayed on the current one; they
are the 12 newer findings of the `fuzz` gate.

**Ethos under AddressSanitizer.** A build of Ethos (the pinned revision)
with AddressSanitizer, a compiler option that stops a program at its
first out-of-bounds or freed-memory access, ran every case of `tests`,
`proofs`, `options`, `cli` and `bignum` (8,869) and every saved fuzzing
finding. It reported one memory error, a read past the end of a variable
made by `(eo::var t)` with one argument (the second item of the first kind
below, reported on cvc5/ethos#257). Nothing else, so in particular no
use of freed memory under `--stats`.

## Platforms

Ethos's CI builds and tests on Linux, macOS and Windows, each on x86-64 and
arm64. pathos's CI (job `platforms`) uses the same six runners and the same
GMP packages (on macOS Homebrew's current GMP, not Ethos's bottle for
macOS 12, which newer runner images refuse), builds the reference Ethos on
each, and runs there:

- `cargo build --release` and `cargo test`, debug and release. On Windows
  with Rust's MSVC toolchain; the release binaries are linked statically
  on Linux and Windows, as Ethos's are, and uploaded on pushes to `main`
  with `LICENSE` and `licenses/` (`scripts/package`): the LGPL v3 text for
  `malachite`, as Ethos ships it for GMP, and the other dependencies'
  licence files;
- the `tests`, `cli` (its command-line cases and the regressions under the
  `--stats` options), `bignum` and `fuzz` gates, and on Windows `tests`
  once more on a checkout with CR LF line ends, which is what Ethos's own
  CI tests there;
- `scripts/platform-probe`: both binaries on line endings, Ctrl-Z, bytes
  above 127, how files are named, found and printed, and the depth of the
  three recursions;
- `scripts/unsafe-reach`, for the per-platform tables of
  [dependencies.md](../dependencies.md).

Results of CI run 43637950215 (commit `69f7ece`, 2026-11-14); every step
of every job passed:

| Platform (runner) | `tests` | `cli` | `bignum` | `fuzz` | Probe |
| --- | --- | --- | --- | --- | --- |
| Linux x86-64 (`ubuntu-22.04`) | 230 agree | 1,192 agree | 7 agree | none still differs | no differences |
| Linux arm64 (`ubuntu-22.04-arm`) | 230 agree | 1,192 agree | 7 agree | none still differs | no differences |
| macOS x86-64 (`macos-15-intel`) | 230 agree | 1,192 agree | 7 agree | none still differs | no differences |
| macOS arm64 (`macos-15`) | 230 agree | 1,192 agree | 7 agree | none still differs | no differences |
| Windows x86-64 (`windows-latest`, Ethos built with MSYS2 MINGW64) | 230 agree; 230 on the CR LF checkout | 1,192 agree, 4 of them accepted Ethos crashes | 7 agree | none still differs | no differences; 5 Ethos crashes |
| Windows arm64 (`windows-11-arm`, MSYS2 CLANGARM64) | 230 agree; 230 on the CR LF checkout | 1,192 agree, 3 of them accepted Ethos crashes | 7 agree | none still differs | no differences; 5 Ethos crashes |

`fuzz` replays 51 of the 53 saved findings there; two need the cvc5
corpus. The Ethos crashes are all the missing file described below.

The cvc5 proof gates, `options` and `perf` run on Linux x86-64
only. Ethos does not behave the same on the six: on Windows it reads and
writes text with CR LF and Ctrl-Z handling, resolves file names through
the file system and prints them in full, and takes the null device for a
terminal; on Linux arm64 the byte `0xFF` is an ordinary character. pathos
does on each platform what Ethos does there
([ethos-differences.md](../ethos-differences.md), "By platform"). What it
cannot match is a crash: on Windows Ethos ends on an uncaught C++
exception when a file does not exist, and pathos reports `Couldn't open
file`; the harness accepts those four cases by name.

## Keeping up with Ethos

Everything above is about one Ethos revision, `REFERENCE_REV` in
`difftest.env` (`bde41a79`). Ethos keeps changing. A workflow of its own,
`.github/workflows/drift.yml` ("Drift from Ethos and logos main", its
`drift` job; the `logos` job is the next section's), runs every night
and on demand, apart from CI and blocking nothing. On Linux x86-64 it
builds Ethos at the current `main` of cvc5/ethos and
compares pathos's `main` with it, using the pinned harness
(`scripts/drift`, which also runs locally):

| Comparison | On |
| --- | --- |
| `tests` | Ethos `main`'s own `tests/`, so new regressions are included the night they land |
| `cli` | the harness's command-line cases, and those regressions under the `--stats` options |
| `bignum` | the large-number cases |
| `fuzz` | the saved fuzzing findings |

The cvc5 proofs are not part of it: they need a cvc5 build and the corpus.

The job's summary names the Ethos commit, says whether it is still
`REFERENCE_REV`, and gives the counts and the cases that differ; the JSON
reports are kept as an artifact. The job is green when everything agrees
and red otherwise, so **a red night means: Ethos has changed in a way
pathos does not follow yet**. It says nothing against pathos at
`REFERENCE_REV`, which CI keeps checking.

Two runs show both outcomes (2026-11-14, pathos `m16`, logos `b3f0b24b`):

| Ethos | Result |
| --- | --- |
| `main`, which is `9217112f`, the pinned revision | green: `tests` 230, `cli` 1,192, `bignum` 7 and `eoc` 1,055 agree, `fuzz` has none still differing. Ethos has not moved since the pin, so this run repeats CI's comparison; it does show that logos's `main` (`b3f0b24b`, newer than the pinned `a3232131`) still compiles the same. CI run 43649112013 (started by the push that merged milestone 16 into `main`), and the same locally. |
| `6cfb7ba7`, three commits before the pin (on demand, input `ethos_rev`) | red: the four checker comparisons agree, `eoc` differs on 156 of 1,055 cases, the `lean` runs, whose output Ethos PR #255 changed after that commit. This is what a night looks like after Ethos changes the Lean output. CI run 43649127728 (on demand), and the same locally. |

When it is red:

1. Read the summary: which Ethos commit, which comparison, which cases.
   `scripts/drift --rev <commit>` reproduces it; going back commit by
   commit from Ethos `main` finds the change that did it.
2. Port the change to pathos, in a milestone of its own, as any other
   behaviour of Ethos: read the C++ of the commit, match the binary, add
   tests. If the red is in `build` (Ethos needs something new to build) or
   the harness cannot handle the new Ethos, the harness needs the change
   first; that is the harness's owner's.
3. Move `REFERENCE_REV` (and `HARNESS_COMMIT`, and `LOGOS_REV` if logos
   moved with it) in `difftest.env` to the new revision in that same
   milestone, and rerun `scripts/full-check`.
4. Until then the job stays red every night, on purpose; it can be
   switched off in GitHub's Actions page if the port will take long.

Two limits: GitHub stops scheduled workflows in a repository without
activity for 60 days (starting one by hand turns them on again), and the
job compares `main` with `main`, so a change on an Ethos branch shows
only once it is merged.

## Keeping up with logos

pathos also pins logos: `LOGOS_REV` in `difftest.env`, which is the
revision the compiled checker is generated from (`scripts/generate-cpc`,
`generated/cpc-checker/GENERATED.md`) and, as `LOGOS_PROOFS_REV` in
`proofs/pins.env`, the one the proofs are about. logos keeps changing too,
and a change to its signature or to the Lean the end-to-end theorem is
stated with means more than bumping the pin (logos #537 changed
`$seq_eval`, and the checker had to be regenerated; nothing said so for
hours). The second job of the same workflow, `logos`, says so every night,
in a few minutes and without building any Lean, with
`scripts/logos-drift` (which also runs locally):

1. It resolves cvc5/logos's `main` (`LOGOS_REPO`; daniel-larraz/logos is a
   fork, not the reference). If it is the pin: green, "logos `main` is the
   pin".
2. Otherwise it lists the commits since the pin, with the pull requests
   their subjects name, and sorts the files that changed: what the
   generator reads (`install/defs/Cpc.cached.eo`, `Cpc.eos`, `smt.eos`,
   `install/install-sig.sh`) and the Ethos logos pins
   (`install/get-eo-compiler.sh`); logos's Lean outside the proofs (`Cpc/`,
   `CpcMini/`); its proofs (`*/Proofs/`); the rest.
3. If the generator's input changed, it regenerates the compiled checker
   at `main` with the pinned Ethos (`scripts/generate-cpc --out`, into
   `target/logos-drift`; nothing in the tree is written), compares it with
   `generated/cpc-checker` program by program (added, removed, changed,
   constructors, files), checks that every removed program is gone from
   logos's signature (the count of programs may drop only for programs
   removed upstream), and runs `cargo check` on the crate. It also says
   whether logos now pins another Ethos than the one the checker is
   generated with, and whether the Lean that Ethos writes is still logos's.
4. It compares, between the pin and `main`, the text of the logos
   declarations that `proofs/PathosProofs/Top.lean`, `TopCore.lean`,
   `TopArgs.lean` and the Masks name, in `Cpc/` and `CpcMini/`:
   `correct___eo_is_refutation` (its statement), `eo_satisfiability`,
   `argListAssumes`, the three hypotheses (`TranslatableAssumptionList`,
   `CmdListTranslationOk`, `eo_is_refutation`) and what they are made of,
   `__eo_checker_is_refutation`, `__eo_to_smt`, `CRule`, ... (19 names now;
   the list is read from those files, so it follows them).

The job is **red when a re-pin would need more than a bump**: the
regenerated checker differs from the committed one, it could not be
generated or does not build, logos moved to another Ethos, or one of
those declarations changed. It is green, with a notice, when `main` moved
only in proofs and other files: then moving the pins is all a re-pin is.
Like the Ethos job it blocks nothing.

Four runs show the outcomes (2026-12-02, pathos `982b2f88`, locally;
times on a warm work directory, the first run takes about a minute more
to clone logos and build the generator):

| logos | Result |
| --- | --- |
| `f27ef6c1`, the pin (`--main f27ef6c1`) | green: "logos `f27ef6c1` is the pin" (under a second) |
| `f27ef6c1` against the pin `141dcb20` (`--pin 141dcb20 --main f27ef6c1`): #541 | green, with a notice: 35 files of proofs changed, the generator's input did not, none of the 34 declarations changed |
| `main`, `c534ee9c`: #535, #539 and #506 | red (13 s): the checker goes from 1,101 programs to 1,109 (13 added, 5 removed upstream, 5 changed: `$eo_cmd_step_proven`, `$eo_prog_re-opt-elim`, `$eo_prog_re-union-const-elim`, `$eo_to_smt`, `$smtx_typeof`), it builds; `CRule` and `__eo_to_smt` changed |
| `f27ef6c1` against the pin `2db2e487` (`--pin 2db2e487 --main f27ef6c1`): #537, #536, #541 | red (31 s): 1,103 programs to 1,101 (the two rules #536 removed), 3 changed, `$seq_eval` among them (#537); `CRule` changed |

When it is red: re-pin in a milestone of its own. Move `LOGOS_REV`,
`LOGOS_PROOFS_REV` and the other places `scripts/proofs-build` checks
together, regenerate (`scripts/generate-cpc`, `scripts/generate-mini`),
update the hand-written proofs the changed declarations touch (the Masks
of new rules, for one), and if logos moved to another Ethos, move
`scripts/generate-cpc`'s Ethos (and `REFERENCE_REV`, as the previous
section says) first. `scripts/logos-drift --main <commit>` reproduces a
night's report; `--pin <rev>` takes another revision as the pin.

## Where pathos differs from Ethos

The full list, with the Ethos source location of each item, is
[ethos-differences.md](../ethos-differences.md). It also lists 16 behaviours
of Ethos that look like bugs and that pathos reproduces on purpose (for
example, the character after a one-letter keyword is lost). Those that
contradict the user manual or change what is accepted or printed, and the
crashes below, were reported to Ethos with reproducers on 2026-11-14 and
2026-11-15: cvc5/ethos#257 to #269 and #271.

**1. Ethos crashes or reads out of bounds; pathos reports an error.** None
is in the corpus; the fuzzing runs found most of them.

- The nil terminator of an operator whose type is not a function type,
  `step-pop` with no assumption: Ethos reads past the end; pathos finds no
  terminator, or fails the step. (The other inputs of this kind that this
  list had for Ethos `9217112f`, such as an `eo::` operator without an
  argument it reads, `(eo::var t)`, `-/5` and a NUL character in a quoted
  symbol, are errors in Ethos since `c7d3db90`, and pathos gives the same
  errors since milestone 26.)
- `ethos-eoc`: a stage that indexes a term's children on the strength of a
  debug-only assertion reads outside the term; `pathos-eoc` stops with
  `<Stage>: unexpected term: ...`.
- Recursion deeper than the stack: a segmentation fault in Ethos, a
  controlled abort in pathos, on fewer inputs.

**2. Output that differs by design.**

- pathos does not print the `Fatal failure within <function> at <file>`
  line and exits with status 1 on an error instead of aborting.
- Under `--stats`, the times and the term-store counters (`mkExprCount`,
  `newExprCount`, `deleteExprCount`, `symCount`, `litCount`) are pathos's
  own; rule and program counts are Ethos's.
- `--show-config` prints pathos's name and version.
- `--write-snapshot=FILE` and `--snapshot=FILE` exist only in pathos.
- `pathos-eoc` reports a stage's fatal error when the command being read
  ends, with exit status 1; its fallback directories come from its own
  build, not from CMake.

**3. Anything else.**

- A size limit: pathos's terms are 32-bit handles, so a run that needs more
  than 2^32 - 1 terms ends with `Term store limit exceeded` (tens of
  gigabytes; Ethos has no such limit). The store also refuses a term with
  a number of children its kind cannot have; nothing in pathos builds one.
- Ethos can forget a term that is still in use when it frees another, and
  then builds a second copy that it does not consider equal to the first:
  `eo::eq` is `false` on two equal terms, and a step can be rejected with
  the same formula as "Proves" and "Expected". It needs a signature with a
  single applied symbol, or an overloaded one, so no gate but `fuzz` shows
  it; pathos keeps one term for equal terms (cvc5/ethos#271).
- Not observed, but possible: `eo::hash` and `eo::cmp` number terms as they
  are first seen, and Ethos forgets a number when it frees the term, which
  pathos never does; and Ethos orders some maps by the address of a term,
  pathos by creation, which shows in the order of a `Context [...]` line
  and of some warnings. No case in any gate depends on either.
- `--stats` on the two largest proofs overflows a fixed-width column in
  both, at different places because the times differ.

## Questions for the Ethos developers

1. **Is a snapshot trusted like the signature it was made from?** A
   snapshot (`--write-snapshot`) stores the checker's state after loading a
   signature, so that proofs need not load CPC again. pathos uses one only
   if the signature files are unchanged and the file's checksum fits; a
   damaged file is ignored. The checksum is not a signature: a file forged
   on purpose can hold a rule that proves anything, exactly as an edited
   signature file can. (It cannot make the checker panic: the reader
   rejects a state that no signature gives where the checker would rely on
   it; [panics.md](../panics.md), "Open".) Should a snapshot be trusted like
   the signature it was made from, or does it need more than a checksum,
   such as a signature of its own?
2. **Should the evaluation hooks stay?** Ethos's plugin interface lets a
   plugin take over the evaluation of programs and operators. pathos has
   the same hooks (`EvalPlugin`), but none of the seven eoc stages uses
   them, so no gate exercises them. Keep them for plugins to come, or
   remove them?
