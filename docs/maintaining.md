# Maintaining pathos: keeping up with Ethos and logos

pathos is built from two projects that keep changing, and pins a revision
of each:

- **Ethos.** Its `rust-meta` stage compiles the checker that `pathos` runs
  (`scripts/generate-cpc`, at the Ethos commit that
  `generated/cpc-checker/GENERATED.md` names), and its C++ checker is the
  reference for pathos's front end and for `pathos-eo` (`REFERENCE_REV` in
  [difftest.env](../difftest.env)). The two may differ, and today they
  do, by commits that change only the generator and, since #321 and
  #322, by two parser changes the front end has not followed: the checker is
  generated at `4ee814e0` (cvc5/ethos#323, the faster compiled checkers,
  past #321 and #322, which change only the parser and leave the
  generated checkers as at `f9f16331`; before it #320 (`8df3dbe0`): rust-meta's runtime returns
  the argument of `eo::list_setof` when no element repeats, and #319, an
  error for a proof file named `*.eo`), and the reference is `60552d6d` (the reference moved there from
  `4387d4c6` once pathos followed #315, a tighter parser: no `eo::`
  symbols, `program`, `declare-rule` or `declare-parameterized-const` in
  proofs; the other three commits since, #316 and #317, rust-meta's
  runtime and caches, and #318, lean-meta, change only the generators).
  logos pins `604726b5`, nine commits before the reference (#307, #309, #313 and
  #315, which change only the C++ checker's front end, #311, a trace
  line, and #314, #316, #317 and #318, which change only the
  generators).
- **logos.** Its CPC signature is what the checker is compiled from
  (`LOGOS_REV` in `difftest.env`), and its Lean definitions and soundness
  proofs are what the theorem is about and rests on (`LOGOS_PROOFS_REV` in
  [proofs/pins.env](../proofs/pins.env)). The two are the same revision
  (`dd15961a`), and `scripts/proofs-build` checks that the other places
  that name it agree.

A workflow of its own, [drift.yml](../.github/workflows/drift.yml) ("Drift
from Ethos and logos main"), runs every night and on demand, apart from
CI and blocking nothing. Its two jobs say whether the current `main` of
each project has moved in a way pathos does not follow yet.

## Keeping up with Ethos

The workflow's `drift` job builds Ethos at the current `main` of
cvc5/ethos on Linux x86-64 and compares pathos's `main` with it, using the
pinned harness (`scripts/drift`, which also runs locally):

| Comparison | On |
| --- | --- |
| `tests` | Ethos `main`'s own `tests/`, so new regressions are included the night they land |
| `cli` | the harness's command-line cases, and those regressions under the `--stats` options |
| `bignum` | the large-number cases |
| `fuzz` | the saved fuzzing findings |

These compare `pathos-eo` with `ethos`, which exercises the front end that
`pathos` shares with `pathos-eo` (the lexer, the parser and elaboration).
The cvc5 proofs are not part of it: they need a cvc5 build and the corpus.

```sh
scripts/drift                 # against cvc5/ethos main
scripts/drift --rev <commit>  # against another revision
```

The job's summary names the Ethos commit, says whether it is still
`REFERENCE_REV`, and gives the counts and the cases that differ; the JSON
reports are kept as an artifact. The job is green when everything agrees
and red otherwise, so **a red night means: Ethos has changed in a way
pathos does not follow yet**. It says nothing against pathos at
`REFERENCE_REV`, which CI keeps checking.

When it is red:

1. Read the summary: which Ethos commit, which comparison, which cases.
   `scripts/drift --rev <commit>` reproduces it; going back commit by
   commit from Ethos `main` finds the change that did it.
2. Port the change to pathos, on a branch of its own, as any other
   behaviour of Ethos: read the C++ of the commit, match the binary, add
   tests, and record it in [ethos-differences.md](ethos-differences.md).
   If the red is in `build` (Ethos needs something new to build) or the
   harness cannot handle the new Ethos, the harness needs the change
   first; that is the harness's owner's.
3. Move `REFERENCE_REV` (and `HARNESS_COMMIT` if the harness moved) in
   `difftest.env` to the new revision on that same branch, and rerun
   `scripts/full-check`. `difftest.env` defines what "matches Ethos"
   means, so a change to it is the user's to make or approve.
4. Until then the job stays red every night, on purpose; it can be
   switched off in GitHub's Actions page if the port will take long.

Moving the Ethos that compiles the checker is a separate step: it is a
re-pin of the generated checkers and of the proofs about them (see the
next section's "Re-pinning").

Two limits: GitHub stops scheduled workflows in a repository without
activity for 60 days (starting one by hand turns them on again), and the
job compares `main` with `main`, so a change on an Ethos branch shows
only once it is merged.

## Keeping up with logos

A change to logos's signature, or to the Lean the end-to-end theorem is
stated with, means more than bumping the pin (logos #537 changed
`$seq_eval`, and the checker had to be regenerated; nothing said so for
hours). The workflow's second job, `logos`, says so every night, in a few
minutes and without building any Lean, with `scripts/logos-drift` (which
also runs locally):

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
   declarations that `proofs/PathosProofs/Top.lean` and `TopCore.lean`
   name, in `Cpc/` and `CpcMini/`: `correct___eo_is_refutation` (its
   statement), `eo_satisfiability`, `argListAssumes`, the three hypotheses
   (`TranslatableAssumptionList`, `CmdListTranslationOk`,
   `eo_is_refutation`) and what they are made of,
   `__eo_checker_is_refutation`, `__eo_to_smt`, `CRule`, ... (the list is
   read from those files, so it follows them).

```sh
scripts/logos-drift                   # cvc5/logos main against LOGOS_REV
scripts/logos-drift --main <commit>   # another revision in place of main
scripts/logos-drift --pin <rev>       # another revision as the pin
```

The job is **red when a re-pin would need more than a bump**: the
regenerated checker differs from the committed one, it could not be
generated or does not build, logos moved to another Ethos, or one of
those declarations changed. It is green, with a notice, when `main` moved
only in proofs and other files: then moving the pins is all a re-pin is.
Like the Ethos job it blocks nothing.

Four runs show the outcomes (2026-12-02, pathos `982b2f88`, locally;
times on a warm work directory, the first run takes about a minute more
to clone logos and build the generator). The program counts are of that
time; the checker has 1,134 programs at `dd15961a`.

| logos | Result |
| --- | --- |
| `f27ef6c1`, then the pin (`--main f27ef6c1`) | green: "logos `f27ef6c1` is the pin" (under a second) |
| `f27ef6c1` against the pin `141dcb20` (`--pin 141dcb20 --main f27ef6c1`): #541 | green, with a notice: 35 files of proofs changed, the generator's input did not, none of the declarations changed |
| `main`, `c534ee9c`: #535, #539 and #506 | red (13 s): the checker goes from 1,101 programs to 1,109 (13 added, 5 removed upstream, 5 changed: `$eo_cmd_step_proven`, `$eo_prog_re-opt-elim`, `$eo_prog_re-union-const-elim`, `$eo_to_smt`, `$smtx_typeof`), it builds; `CRule` and `__eo_to_smt` changed |
| `f27ef6c1` against the pin `2db2e487` (`--pin 2db2e487 --main f27ef6c1`): #537, #536, #541 | red (31 s): 1,103 programs to 1,101 (the two rules #536 removed), 3 changed, `$seq_eval` among them (#537); `CRule` changed |

### Re-pinning

When the job is red, re-pin on a branch of its own (`scripts/repin` does
steps 1 to 4 but for `REFERENCE_REV` and the hand-written proofs; the re-pin dry run below tries them every night):

1. If logos moved to another Ethos, move `scripts/generate-cpc`'s Ethos
   first (and `REFERENCE_REV`, as the previous section says, if the
   checker of `src/` changed too).
2. Move `LOGOS_REV` (`difftest.env`), `LOGOS_PROOFS_REV`
   (`proofs/pins.env`) and the other places `scripts/proofs-build` checks,
   together.
3. Regenerate: `scripts/generate-cpc` and `scripts/generate-mini` write the
   crates, their Lean and their generated proofs; nothing under
   `generated/` or the generated Lean files is edited by hand.
   `scripts/generate-cpc --check --from-note` (CI's `generated` job) then
   says the crates are what the pinned revisions generate.
4. Translate again if the crates changed (`scripts/proofs-build
   --translate`, and `--cpc --translate`; [proofs.md](proofs.md), "What
   there is"), and update the hand-written proofs that a changed
   declaration touches.
5. Run the Proofs workflow (`proofs.yml`) on the branch: the theorem, the
   proofs of all programs, the axiom audit and the heartbeats' check
   (`scripts/proofs-heartbeats`; a new logos or Aeneas can make commands
   heavier, and an entry of `proofs/heartbeats-allowed.txt` needs a reason)
   must pass at the new pins before the branch lands. logos's CI publishes the build of its proofs
   for each commit of its `main` (the pre-release `build-<commit>` of
   cvc5/logos), which the workflow downloads (`scripts/logos-proofs-fetch`)
   instead of building them for hours; [proofs.md](proofs.md), "Building
   it", has what that costs in trust and what happens when there is no
   such build.
6. If the generated proofs changed a lot (many parts, or proofgen itself),
   dispatch the Proofs workflow with `fresh` once the branch is green, and
   write the parts' times into `proofs-cpc/part-seconds.tsv`, which the
   plan uses to balance the batches: `scripts/proofs-plan times` on the
   logs of several from-scratch runs of the same parts, each run's once
   (`gh run view RUN --log`, or its batch jobs', `--job ID`), e.g. that
   `fresh` run and the next Sunday's scheduled one. It writes each part's
   average: one run's times would bake each batch's runner speed into its
   parts ([proofs.md](proofs.md), "Building it"). Until there is a second
   run, one run's logs will do, and the table is written again with both.

Until cvc5/logos#544 (2026-12-03) logos's own CI built only a sample of
its rules' proofs, and twice a logos revision whose proofs did not build
was found by pathos's Proofs run (`2db2e487` and `0302791e`;
[history/proofs-journal.md](history/proofs-journal.md)). Since then it
builds all of them on every pull request that is ready for review and on
`main`, and a build that logos publishes is of all of them.

### The re-pin dry run

When logos `main` moves, [repin-dry-run.yml](../.github/workflows/repin-dry-run.yml)
("Re-pin dry run") tries the re-pin on a throwaway branch and opens a pull
request only when nothing in it needs more than a person's finishing
touches (below). Its tool, `scripts/repin`, is also how a re-pin is done
by hand:

```sh
scripts/repin --tools DIR                  # to logos main and the Ethos it pins
scripts/repin --logos-rev R --ethos-rev E --tools DIR
scripts/repin plan                         # what would move; changes nothing
scripts/repin comments --before main       # the comments beside the pins that moved
scripts/repin superseded --base B          # whether main re-pinned since commit B
```

It moves `LOGOS_REV`, the pins that `scripts/proofs-build` checks
(`LOGOS_PROOFS_REV`, both lakefiles and manifests) and
`scripts/generate-cpc`'s Ethos and CpcMini logos, regenerates both checkers with their program proofs
(`scripts/generate-cpc`, `generate-mini`), translates each crate that
changed with the Charon and Aeneas that `scripts/aeneas-setup` installed in
DIR (`scripts/proofs-build [--cpc] --translate DIR --write`), and prints a
summary, also as JSON (`--json`). Run again, it does nothing. Decided by
Daniel on 2026-12-05:

- **The generator's Ethos** is the one logos pins (`ETHOS_VERSION` in its
  `install/get-eo-compiler.sh`), unless pathos's current one descends from
  it, which then stays; the summary says which of the two applied.
- **In `difftest.env` it moves only `LOGOS_REV`**, with the other logos
  pins; every other line (`REFERENCE_REV`, `HARNESS_COMMIT`, `LOGOS_REPO`,
  ...) is the user's to change and must stay byte for byte as it is. It
  never moves Lean, Mathlib or Aeneas either, and it fails if any of these
  changed. If logos at the new revision builds with another Lean, Mathlib
  or Aeneas, the re-pin is red with that reason: it is not mechanical.
- **What a person must still do** is listed under "Before merging" in the
  summary and in the pull request: every comment beside a pin that moved
  (as `file:line` and its text: the comment block above the pin, and any
  other comment of those files that names an old revision), which still
  describes the old revisions.
- **A removed program** counts as removed upstream when logos no longer
  declares it, or declares it as a `define` (as cvc5/logos#540 did with
  `$poly_mul_mon`); the summary lists the two apart. One that logos still
  declares as a program or a rule makes the re-pin red.

The workflow starts an attempt nightly (05:37 UTC, after Drift) and on
demand, when logos `main` or its Ethos is not the pin: it runs
`scripts/repin` on top of `main`, force-pushes the commit to the throwaway
branch `repin/dry-run` and dispatches CI and Proofs (not fresh) on it. If
logos has not yet published the build of its proofs for the new revision
(the release `build-<commit>` that Proofs fetches; above, step 5), it
waits for the next night instead of making Proofs build them for hours (a
dispatch with `without_release: build` does not wait). Every two hours it
looks at the attempt's runs (the commit status `repin-dry-run` says
pending, success or failure), and when both are done it gives the
verdict, from the logs of every job of the Proofs run (CpcMini's audit in
its job, the full CPC's in `final`, or in `base` when there were no
batches, the modules that failed in any of them). **Green** is all of:

- CI and Proofs green;
- the axiom audit of both projects: no `sorry`, no axiom outside
  `proofs/axioms-allowed.txt`, and the same assumptions as main's last
  green Proofs run (31 for CpcMini, 33 for CPC now);
- every program of each regenerated checker has a generated proof, unless
  it had none before either (CPC: all of them);
- the number of programs drops only for programs removed upstream (above).

Then it pushes the same commit to `repin/pr` and opens a pull request to
`main` (or updates the open one); its checks are the dry run's CI and
Proofs, as they are the commit's. Anything else is **red**: the run's
summary says what (the modules whose proofs failed, the programs, the
audit), the commit stays on `repin/dry-run` for a look, and no pull request
is opened. A red re-pin is tried again when logos, its Ethos or `main`
moves. An attempt is **superseded** when `main` was re-pinned by hand
since its base (`scripts/repin superseded --base B --main M` compares
every pin the re-pin moves at the two commits; other commits on `main` do
not count): its re-pin would move those pins back, so it opens or updates
no pull request (the status says `error`, "superseded: main re-pinned",
and the summary which pin moved from what to what), an open pull request
from such an attempt is closed with a comment saying why, and the next
nightly run starts a new attempt from `main` if logos `main` is still
ahead of its pins. Red or green, the verdict removes `repin/dry-run`'s cache entries
(logos's proofs for the new revision, about 2 GB, and pathos's unfinished
build), which main cannot use; so does a re-pin that is red before CI and
Proofs.

An attempt costs about an hour of the re-pin job (most of it Aeneas on the
CPC crate) and, with logos's build fetched, a Proofs run of 10 to 70
minutes after the logos job (more when the re-pin changed many generated
parts); with logos's proofs built instead, up to about 7 hours more. Its
manifest is new, so the Lean packages' cache, which only main saves,
misses: the first logos job builds Aeneas's library and passes it to the
run's other jobs as an artifact ([proofs.md](proofs.md), "Building it").
The workflow's header comment has the details.

## Job conditions in the Proofs workflow

`logos-proofs-2` and `logos-proofs-3` are skipped whenever the first job
finds logos's proofs built, which is most runs. In GitHub Actions, a job's
`if:` without a status function means `success() && …`, and `success()` is
false whenever any job before it, however far up, was skipped. So every
job that runs after them must say `!cancelled()` (or `always()`) and test
the results it depends on explicitly, e.g.
`!cancelled() && needs.proofs.result == 'success'`. On 2026-12-03 and
2026-12-04 the branch cleanup and the batches of the parallel build were
silently skipped for want of it.
