# pathos

**pathos is a verified proof checker for CPC**, the proof calculus cvc5
writes. `pathos proof.cpc` answers `correct`, `incorrect` or `incomplete`,
as logos does. Its checker is not written by hand: Ethos's `rust-meta`
stage compiles it into Rust (`generated/cpc-checker`) from the CPC
signature of [logos](https://github.com/cvc5/logos), whose Lean
definitions give CPC its meaning and whose proofs show the calculus sound.
Charon and Aeneas translate that Rust to Lean, and pathos proves in Lean,
with no `sorry`, that whenever the compiled checker returns `Correct` on a
list of assumptions and a proof, the assumptions are unsatisfiable as
logos defines it (`check_proof_correct_64` in `PathosProofs.Top`, on a
64-bit platform). The proof imports logos's own soundness proofs, and
every one of the checker's 1,134 programs is proved.

What the theorem does not cover, and so what is trusted: the front end
that reads the proof file and builds the checker's input (pathos's parser
and elaborator, shared with `pathos-eo`, and the adapter), which is tested
against Ethos and logos but not verified; the small untranslated part of
the checker crate (`front.rs`: the checker's thread and text helpers, and
the parsing and printing of numbers); Lean's three axioms, the only
assumptions (`proofs/axioms-allowed.txt`, enforced by
`scripts/proofs-axioms`; the checker's integer and rational arithmetic is
translated and proved); that Charon and Aeneas give the Rust its meaning;
logos's definitions of CPC's semantics (and, for a downloaded build of
logos's proofs, the logos CI run that built it); Lean's kernel; and the
Rust toolchain that builds the binary. The theorem is partial correctness of `correct`:
`incorrect`, `incomplete`, errors and runs that do not finish carry no
guarantee.

**[docs/trust.md](docs/trust.md)** says this on one page, with how to
check it yourself.

pathos contains no `unsafe` code (the compiler enforces it) and no C or
C++; its dependencies' `unsafe` code is traced and justified line by line
([docs/dependencies.md](docs/dependencies.md)).

## Using it

```sh
cargo build --release --locked
target/release/pathos proof.cpc
```

CPC is built in, so `pathos` takes no signature; the proof's `include`
and `reference` commands are read and ignored. It exits with status 0 for
`correct`, 1 for `incorrect` and 2 for `incomplete`; a proof it cannot
read is an error on standard error, with status 1 and no verdict.
`--explain` says which command of an incorrect proof the checker does not
accept; [docs/pathos-cpc.md](docs/pathos-cpc.md) has the other options and
how a proof is checked.

## What is in the repository

- `crates/pathos`: the `pathos` binary, its front end's adapter to the
  compiled checker, and `--explain`.
- `generated/cpc-checker`: the compiled checker (crate
  `pathos-compiled-checker`), written by `scripts/generate-cpc` and never
  edited by hand; `generated/cpcmini-checker`, the same for CpcMini,
  logos's calculus of five rules.
- `proofs/` and `proofs-cpc/`: the Lean proofs, for CpcMini and for the
  full CPC ([docs/proofs.md](docs/proofs.md)).
- `crates/pathos-syntax`, `-term`, `-check`, `-elab`: the front end,
  shared by `pathos` and `pathos-eo`.
- `crates/pathos-eo`: `pathos-eo`, below.

## `pathos-eo`, the Eunoia interpreter

`pathos-eo` checks proofs against any Eunoia signature by interpreting it,
as the `ethos` checker does. It takes the same inputs and options, and
gives the same verdicts and the same error messages, with the same
positions; it is checked against Ethos `01cb82e7` (`main` on 2026-12-14)
by differential testing on the five platforms Ethos's CI covers (Linux
and Windows, each on x86-64 and arm64, and macOS on arm64). It is not part of the
verified pipeline, and pathos no longer aims to replace Ethos with it; it
stays as a secondary tool, and the comparisons with Ethos are also what
tests the front end `pathos` shares with it. (Until 2026-11-16 `pathos`
was the name of the binary that is now `pathos-eo`; until 2026-12-03 the
repository also had `pathos-eoc`, a port of `ethos-eoc`, removed because
the verified pipeline compiles the checker with Ethos's own.)

```sh
target/release/pathos-eo proof.cpc               # as `ethos proof.cpc`
target/release/pathos-eo --include=cpc.eo proof.cpc
```

Every option of `ethos` works the same way in `pathos-eo` (`pathos-eo
--help`). Two are pathos's own, and `--help` does not list them, since
its output is kept identical to Ethos's:

- `--write-snapshot=FILE SIG.eo` loads a signature and saves the checker's
  state to `FILE`. It needs no `--parse-signature`: the file it is given
  is a signature by what the option is.
- `--snapshot=FILE` starts from that state instead of loading the
  signature again, which roughly halves the time on cvc5's proofs.
  A snapshot whose signature files have changed, or which is damaged,
  is ignored, and the signature is loaded as usual.

On the cvc5 proofs `pathos-eo` took about 44% of Ethos's time and much
less memory (3.7 GiB against 24.3 GiB on the largest, a 453 MB proof;
measured 2026-11-16, [docs/history/evidence.md](docs/history/evidence.md)).

## How it is checked

**The proofs.** The Proofs workflow
([proofs.yml](.github/workflows/proofs.yml), nightly and on demand) builds
CpcMini's proofs and the full CPC's with `scripts/proofs-build` (the full
CPC's split over up to six jobs side by side), and each ends with the
axiom audit (`scripts/proofs-axioms`: no `sorry`, no axiom outside
`proofs/axioms-allowed.txt`). The top-level theorem imports
logos's proof of every rule of CPC, about five hours of Lean on a
standard runner; [logos-proofs.yml](.github/workflows/logos-proofs.yml)
first downloads the build of those proofs that logos's CI publishes for
the pinned revision (`scripts/logos-proofs-fetch`), and otherwise builds
them in up to three jobs in a row. Built modules are cached, and every
Sunday pathos's proofs are built from scratch. See
[docs/proofs.md](docs/proofs.md), "Building it".

**CI** ([ci.yml](.github/workflows/ci.yml)), on every push to `main` and
every pull request:

- `rust`: formatting, the panic audit against the commit it audits
  (`scripts/check-panics`), the proofs' pins, overflow setting and
  translation stamps (`scripts/proofs-build --no-build`, for both
  projects), Clippy, and the tests in debug and release builds;
- `generated`: both compiled checkers regenerated from the Ethos and
  logos commits their `GENERATED.md` names, and compared with the
  repository (`scripts/generate-cpc --check --from-note`);
- `regressions` and `platforms`: the `tests`, `cli`, `bignum` and `fuzz`
  comparisons with Ethos, on Linux and then on each of the six
  platforms, with `scripts/platform-probe` for what depends on the
  platform (line endings, file names, stack depth) and
  `scripts/unsafe-reach` when what it measures may have changed.

The comparisons with Ethos use a harness
([`tools/difftest`](https://github.com/daniel-larraz/ethos/tree/difftest-harness/tools/difftest)
in a fork of Ethos, pinned by commit in [difftest.env](difftest.env)),
which runs Ethos and `pathos-eo` on the same inputs and compares the
outcome, every error message and the output. `scripts/difftest <gate>`
runs one comparison:

| Gate | What both checkers run on |
| --- | --- |
| `tests` | Ethos's 230 regressions |
| `cli` | command-line cases, and everything under the `--stats` options |
| `proofs`, `large` | 400 cvc5 proofs, and 43 of 1 MB or more (needs a cvc5 corpus; see the harness README) |
| `options` | the regressions and proofs under every non-default option |
| `bignum` | arithmetic on numbers up to a million bits |
| `fuzz` | the inputs on which fuzzing found the two to differ |
| `snapshot` | the regressions and proofs, pathos starting from a snapshot |
| `perf` | timings, one case at a time |

Set up once:

```sh
git clone -b difftest-harness https://github.com/daniel-larraz/ethos
(cd ethos/tools/difftest && ./difftest.py build-ref <REFERENCE_REV from difftest.env>)
echo "ETHOS_HARNESS=$PWD/ethos" > .difftest.local
```

then `scripts/difftest tests`, or `scripts/full-check` for everything
(`--quick` leaves out `options` and `perf`). The cvc5 proof gates need a
cvc5 build and up to 24 GB of memory, so they run locally.
`scripts/compare-logos` compares `pathos`'s verdicts with logos's on the
harness's cvc5 proofs, also locally.

CI's release binaries for the five platforms (the `pathos-<platform>`
artifacts of the runs on `main`, with the licence notices) hold `pathos`
and `pathos-eo` (`scripts/package`).

## Keeping up with Ethos and logos

pathos pins one Ethos revision (`REFERENCE_REV` in
[difftest.env](difftest.env), and the commit that compiles the checker, in
`generated/cpc-checker/GENERATED.md`) and one logos revision (`LOGOS_REV`,
and `LOGOS_PROOFS_REV` in [proofs/pins.env](proofs/pins.env)). A nightly
workflow, [drift.yml](.github/workflows/drift.yml), says whether the
current `main` of either has moved in a way pathos does not follow yet:
`scripts/drift` compares pathos with Ethos's `main`, and
`scripts/logos-drift` says whether a move of logos's `main` would need
more than a bump of the pins (the regenerated checker differs, or a logos
declaration the theorem is stated with changed). Both block nothing.
Another nightly workflow, [repin-dry-run.yml](.github/workflows/repin-dry-run.yml),
tries the re-pin to logos's `main` on a throwaway branch (`scripts/repin`),
runs CI and Proofs on it, and opens a pull request when all is green.
[docs/maintaining.md](docs/maintaining.md) says what to do when one is
red, and how to re-pin.

## Documents

Read in this order:

- [docs/trust.md](docs/trust.md): the theorem, what it covers, what is trusted, and how to check it.
- [docs/pathos-cpc.md](docs/pathos-cpc.md): how `pathos` checks a proof: the front end, the adapter, the compiled checker; where it reads a proof differently from logos; measurements.
- [docs/proofs.md](docs/proofs.md): the Lean proofs in detail: layout, building, what is assumed and why, the generated proofs, the top-level theorem, findings.
- [docs/aeneas.md](docs/aeneas.md): how the checker is written for Charon and Aeneas, and translated.

For maintainers:

- [docs/maintaining.md](docs/maintaining.md): keeping up with Ethos and logos; re-pinning.
- [docs/ethos-differences.md](docs/ethos-differences.md): every known difference of the front end and `pathos-eo` from Ethos, and the Ethos behaviour pathos reproduces on purpose.
- [docs/dependencies.md](docs/dependencies.md): every dependency, its `unsafe` code, what of it can run, and why that is sound, per platform.
- [docs/panics.md](docs/panics.md): every place pathos could panic, and why input does not reach it.
- [docs/history/](docs/history/README.md): how pathos was built, when it aimed to replace Ethos: the milestone plan, the reviews, the evidence for the Ethos developers, and the journal of the proofs.

## How it was built

pathos was written by an AI model (Claude) working milestone by milestone,
first as a Rust replacement for Ethos and then, from milestone 27, toward
the verified checker for CPC; a second instance reviewed the early
milestones and kept the comparison harness. The plan and the reviews are
in [docs/history/](docs/history/README.md). The Verus work of milestones
17 to 25 is archived under tags (`archive/verus`, and `archive/m17` to
`archive/m25-*`).

## License

Modified BSD license, as Ethos; see [LICENSE](LICENSE). pathos links
against `malachite`, which is under the GNU LGPL v3
([licenses/lgpl-3.0.txt](licenses/lgpl-3.0.txt)); as for Ethos with GMP,
pathos and the combined binary stay under the BSD license.
