# pathos

pathos is a verified proof checker for CPC, the proof calculus cvc5 writes.
The `pathos` binary runs a checker that Ethos's `rust-meta` stage compiles
from logos's CPC signature (`generated/cpc-checker`), behind pathos's own
front end, and that checker is proved correct in Lean against logos's
semantics: Charon and Aeneas translate it, and `check_proof_correct_64`
(`proofs/PathosProofs/Top.lean`) says that a `Correct` verdict means the
assumptions are unsatisfiable, on 33 assumptions and no `sorry`. The front
end and the adapter are trusted, and tested against Ethos and logos.
pathos no longer aims to replace Ethos. `pathos-eo`, the interpreter for
any Eunoia signature, stays as a secondary tool; it shares the front end
and is compared with Ethos by the difftest harness.

Read first: `README.md`, then `docs/trust.md` (what is proved and
trusted), `docs/pathos-cpc.md` (how `pathos` works), `docs/proofs.md` (the
proofs) and `docs/aeneas.md` (the translation); for re-pinning Ethos or
logos, `docs/maintaining.md`. `docs/history/` (the old milestone brief,
reviews and evidence page) is the record of the earlier goal; it does not
bind current work.

This codebase is yours: how it's built is your call, and you'll keep
building on it. Restructure when the code calls for it.

## Commands

- `cargo build`, `cargo test`, `cargo clippy --all-targets`
- CI (`.github/workflows/ci.yml`) runs on every push to `main` and every pull
  request: `cargo fmt --check`, `scripts/check-panics`,
  `scripts/proofs-build --no-build` (and `--cpc --no-build`),
  `cargo clippy --all-targets -- -D warnings`, `cargo test` in debug and
  release builds; `scripts/generate-cpc --check --from-note` for both
  generated checkers; and `scripts/difftest tests`, `scripts/difftest fuzz`,
  `scripts/difftest bignum` and `scripts/difftest tests --cli
  --stats-option-sets`, on Linux and on each of the five platforms.
  Keep it green: format with `cargo fmt`, and treat Clippy warnings as errors.
- The Proofs workflow (`.github/workflows/proofs.yml`, nightly and on
  demand) builds the Lean proofs, CpcMini's and the full CPC's, audits
  their axioms, and fails on a Lean command of more than 2*10^9 heartbeats
  that `proofs/heartbeats-allowed.txt` does not allow
  (`scripts/proofs-heartbeats`). It can take hours when much has to be built; a change to
  the checkers, the proofs or their pins needs a green run.
- `scripts/proofs-build [--cpc]` builds the proofs locally under a memory
  cap and runs `scripts/proofs-axioms`; `--no-build` runs only the checks.
- `scripts/full-check` runs `cargo fmt`, Clippy, the tests and the
  comparisons with Ethos, including the cvc5 proof gates, which CI cannot
  run; `--quick` skips the slow `options` and `perf` gates.
- `scripts/difftest <gate> [options]` compares pathos with Ethos (see the
  script's header). Options pass through to the harness, e.g.
  `--filter 'tests/simple'`, `--show-all`, `--report /tmp/r.json`.
- `ETHOS_HARNESS` (set in `.difftest.local`) points at the Ethos checkout
  holding the harness, the reference C++ source (`src/`), the user manual and
  the regressions (`tests/`).

## Rules

- **Never edit the Ethos checkout, the harness, the corpus or
  `difftest.env`.** They define what "matches Ethos" means; a change there
  can make differences disappear without fixing them. If the harness looks
  wrong, stop and say so.
- **Never edit generated code by hand**: `generated/`, and the generated
  Lean (`proofs/MiniChecker/`, `proofs-cpc/CpcChecker/` and the files
  `scripts/generate-cpc` and `scripts/generate-mini` write). Change what it
  is generated from (Ethos's generator and runtime, `scripts/proofgen`) and
  regenerate; CI's `generated` job fails otherwise.
- **The trust does not grow without the user.** No `sorry`, and no
  new entry in `proofs/axioms-allowed.txt` or `proofs/PathosProofs/Trusted.lean`
  without the user. Say in `docs/proofs.md` what a change to the trust is
  and why, and keep `docs/trust.md` true.
- **Re-pins follow `docs/maintaining.md`**: move the pins together,
  regenerate, and run the Proofs workflow on the branch before it lands.
- **The front end matches Ethos.** It is shared by `pathos` and `pathos-eo`
  and trusted by `pathos`, so match the C++ binary, not your reading of it:
  error messages must be identical, including their position and wording.
  When unsure what Ethos does, run the reference binary on a small input.
  Behaviour you think is a bug in Ethos still gets matched; record it in
  `docs/ethos-differences.md`.
- **Memory safety is a requirement, not a preference.** Never relax the
  `unsafe_code = "forbid"` lint. Keep `docs/dependencies.md` up to date, and
  ask the user before adding a dependency that contains `unsafe` code or
  binds C code. Keep `docs/panics.md`'s "pathos (the CPC checker)" section
  in the format `scripts/check-panics` reads.
- **No special cases for particular tests or proofs.** Every fix must follow
  from Ethos's or logos's behaviour in general.

## Finishing work

Errors, failing cases, timeouts and slow builds are ordinary obstacles:
diagnose them and carry on. Stop only for a decision that is the user's
(the trust, the harness, a pin, a performance margin) or for something you
cannot work around.

## Git

Commit as you go on a branch of its own, with messages that say what
changed and why. Don't push, merge into `main` or rewrite history without
the user.

## Reporting

The user reads your report without having watched the work. Say what
passed (CI, the Proofs workflow, the comparisons, with their numbers),
what was hard, what you decided and why, and what the user needs to look
at or decide. Point to files and commits. Mention anything you changed
outside the task's scope.
