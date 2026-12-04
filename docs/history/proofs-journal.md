> **Historical** (split from [proofs.md](../proofs.md) on 2026-12-03). The milestone journal of the proofs: what was proved when, the counts of each stage, the estimates, and the logos revisions that did not build. Kept as the record; [proofs.md](../proofs.md) and [trust.md](../trust.md) describe the proofs as they are. Section names quoted here (e.g. "below", "the handoff") refer to proofs.md or to [handoff-m32.md](handoff-m32.md).

# The proofs: milestone journal

## The opening of this file until 2026-12-03

## The proofs about the compiled checker: setup and a pilot

Milestone 31. The goal that this prepares is a theorem that carries
logos's soundness over to `pathos`: if the Lean that Aeneas writes for the
compiled checker returns `Correct` on handles that stand for assumptions
and commands, then logos's verdict on them is `correct`, and logos's own
theorem gives that the assumptions are unsatisfiable. This milestone built
what such a proof needs and proved a few pieces of it, to find out what
the whole costs. The whole is not proved.

## One Lean project: logos at `v4.36.0` (milestones 31 and 32)

Milestone 31 found the same for logos at `v4.34.0` (`cf187429`), but only
for what `proofs/` builds, `CpcMini`'s proofs. **logos's verification of
all of CPC did need changes to its proofs**, as stage 1 of milestone 32
found (below): what `proofs/` pins is now logos's own move to `v4.36.0`.

| Build, under 8 GiB | Time | Peak |
| --- | --- | --- |
| Aeneas's library | 151 s | 4.3 GiB |
| logos, `CpcMini.Proofs.Checker` (Mathlib from its cache) | 95 s | 1.4 GiB |
| `proofs/`, first build of everything | 196 s | 4.3 GiB |
| `proofs/` from a clean checkout: the translation, the build, the axioms | 335 s | |
| logos, `Cpc.ApiCorrect` and what it imports (stage 1 of milestone 32, at `cf187429`, `LEAN_NUM_THREADS=3`, a cap of 16 GiB, not 8) | 3 h 11 min, to the failures described below | 8.6 GiB for one module, 15.3 GiB for the three |

**logos's verification of CPC at `v4.36.0`**: `lake build Cpc.ApiCorrect`
in logos's `verification` project, with the pins moved and nothing else
changed, was stopped by the 8 GiB cap three times in milestone 31, each run
going on from the last, and never by an error of Lean:

| Run | Cores given (`taskset`) | Ended after | Modules of `Cpc` built by then |
| --- | --- | --- | --- |
| 1 | all 20 | 22.5 min | 151 |
| 2 | 2 | 3 min | 12 more |
| 3 | 1 | 3.5 min | 1 more |

Milestone 31 concluded from the third run that one module needs more than
8 GiB. **That was wrong.** Lake starts as many Lean processes as the
machine has cores whatever `taskset` allows it: a sampler in milestone 32
found 20 of them in the "one core" run, each under 2.5 GiB, 15.4 GiB
together. `LEAN_NUM_THREADS` is what limits Lake: with
`LEAN_NUM_THREADS=2` there are two. The build with that setting is stage 1
of milestone 32. `CpcMini`'s proofs, which the pilot uses, build in 95 s at
1.4 GiB.

**Stage 1's result: logos's CPC proofs needed changes at `v4.36.0`.**
From Lean `v4.35.0` on, Lean checks a comparison such as
`native_zlt x 4294967296` with a symbolic `x` by evaluating `Int.decLt`,
once per unit of the bound, and fails with "(kernel) deep recursion
detected" or "maximum recursion depth has been reached". On logos main
then, 14 modules of `Cpc` failed (cvc5/logos#516). The fix rewrites with
a lemma, `SmtEval.native_zlt_eq : native_zlt x y = decide (x < y)`, where
the proofs unfolded `native_zlt`; a few proof scripts lost lines that newer
Lean no longer reaches. That is cvc5/logos#518 (`a9944ea7`), whose last
commit is the patch for the 10 modules that stage 1 found still failing;
with it `Cpc.ApiCorrect` and logos's default targets build. `CpcMini`
needed none of it.

## How mechanical the program proofs are (milestone 31's report)

### How mechanical the program proofs are

Very, and in a way a generator could follow.

- A `case_i` function is specified by what it answers when its pattern
  matches (`Some` of a handle of the right-hand side, and the shape of the
  input) and when it does not (`None`, and the input is not of that
  shape). Its proof follows the generated code line by line: each store
  operation is one lemma of `Store/Sem.lean` (`unapply`, the construction
  of an operator, `apply`, the comparison of two handles), then a split on
  `Ok`/`Err`, carrying the invariant and the growth of the store.
- The body is "the first case that matches", proved against logos's
  definition by unfolding it and splitting.
- `Frame.lean` proves once that `enter`, body, `leave` is the body.
- A loop adds one induction, a recursive group one induction with a
  statement per function, a cached program the two cache lemmas.

Evidence that it is mechanical: the second case of `$mk_symm` (110 lines),
the recursive case of `$mk_trans` (90 lines) and the last two cases and
the step function of `$eo_state_is_closed` (180 lines) were written
without compiling and passed the first time. What made proofs fail was never the argument, always Lean's surface:
how a tuple pattern or a `let` is reduced, which lemma rewrites a bind,
a `simp` that hits a recursion limit.

The generator has what it needs to write each case's lemma and its proof:
it knows the pattern (so the shape on match and on no match), the
right-hand side (so the logos term), and the sequence of store operations
(so the sequence of lemmas). What it would need from us is a small tactic
that does the per-operation step (apply the lemma, split `Ok`/`Err`, carry
the invariant, transport the `Rep` facts to the new store): today that is
six to ten lines repeated after every operation, about four fifths of
every case proof.

How often a new runtime fact forces edits to finished proofs: adding the
cache to the store's invariant changed three lemmas (`intern_inv`,
`Inv.congr`, `new_spec`) and no program proof; widening `Extends` for the
cache changed two files by six lines. The program proofs only ever use
"the invariant holds" and "the store grew", so what the invariant says can
change under them.

## Generated proofs: the state at milestone 32's first checkpoints

The generator writes the proofs for the full CPC too, into
`generated/cpc-checker`
(`proofs.lean`, `proofs.tsv`, `cache_sem.lean`) and into `proofs-cpc/`,
where they are **built** under the axiom audit (`scripts/proofs-build
--cpc`, stage 5): **625 of 1,103** programs at the end of milestone 5,
with the same 27 assumptions as CpcMini. `proofs.tsv` gives each other
program the first thing it has no proof line for, or why its proof is
held back: `proofs-cpc/unproved.toml` lists the 24 whose generated proof
does not build, each with why. What is left is mostly arithmetic and the
list builtins. `eo::typeof` is supported, as a call of `$eo_typeof`, but
gains nothing yet: `$eo_typeof` calls `$eo_typeof_@from_bools`, which
uses `eo::add`, so the programs with `eo::typeof` wait on the arithmetic
of milestone 7 (the trust decision), not on anything cheap; the survey of
stage 5 counted it as cheap. The CPC is compiled from logos `bdcbd95f`, the
revision the proofs pin (`LOGOS_REV`); before the
reference moved to Ethos `bde41a79` it was logos `a3232131`, with 478 of
1,086.
**76 of CpcMini's 82 programs (all 76 the gate counts)** have one, the four of the pilot among them; only the six datatype operators have none, the four of the pilot
among them; `generated/cpcmini-checker/proofs.tsv` lists every program
with `generated` or the first thing in it that the emitter has no line of
proof for yet. `proofs/MiniProofs.lean` (7,809 lines) elaborates in 16
seconds (3.0 GiB; `$smtx_typeof` adds about 2 s), `MiniCtors.lean` (169 lemmas) in 2 and `MiniEmbed.lean` in 5.

## Generated proofs: CpcMini complete, the CPC on its way (2026-11-21 to 2026-11-27)

**All 76 are proved** (2026-11-21). The last eight (`$eo_typeof`,
`$eo_is_bool_type`, `$eo_push_proven`, `$eo_invoke_cmd_step_pop`,
`$eo_invoke_cmd`, `$eo_invoke_cmd_list`, `$eo_invoke_assume_list` with its
hand-written fold, and `$eo_checker_is_refutation`) waited on `$eo_typeof`'s
selector case.
- **The fix:** with cvc5/ethos#286 and cvc5/logos#521, a function type
  whose parts call a program is built with logos's guarded `__eo_mk_apply`,
  as the runtime's `apply` builds it. The emitter writes `apply_mk_rep`
  for it (Ethos fork `2a9bd4b`).
- **The other six** of the 82 are the datatype operators below, which
  have no logos function.

In the full CPC (484 of 1,103), `$eo_state_proven_nth` and
`$eo_cmd_step_pop_proven` are proved, and:
- `$eo_to_smt` is past `uconst_id` and stops at case 170 (the native
  operation `mk_rational`), with `$eo_to_smt_distinct`,
  `$eo_to_smt_distinct_pairs` and `$eo_to_smt_typed_list_elem_type`
  waiting on it;
- `$eo_mk_premise_list` stops at `eo::cons` with an operator that nests to
  the left (the CPC has some);
- `$eo_cmd_step_proven` stops at its case 556, a literal that is not a
  Boolean;
- `$eo_typeof` is past its selector case and stops at a call of
  `$eo_typeof_@from_bools`.

Since then (2026-11-27, 958 of 1,103): `$eo_mk_premise_list` is proved,
pinned to `and` (see "A requirement that pins an operator"). `$eo_to_smt`
and its three waiting programs are proved, with `$smtx_typeof` and its
bindings and repeat. That took specs of the natives `mk_rational` (an
error for a zero denominator, where logos divides by zero as 0),
`const_id` (as `uconst_id`, with `@c.`) and `zmult`. It also took `Valid`
of SMT bindings (`PathosProofsCpc/Valid.lean`).

## Generated proofs: the CPC at logos `bdcbd95f`

The CPC crate and its proofs are now generated from logos `bdcbd95f`,
which has #521, so the selector's type is guarded in both, as in CpcMini.
They are still not built (stage 5).

## logos revisions whose proofs did not build

**logos `2db2e487` did not build** (found 2026-12-01). cvc5/logos#533
rewrote logos's proofs for list operators guarded by their arguments being
lists; its last regeneration (cvc5/ethos#298) left `__eo_list_concat` with
only the nils' equality, which implies the rest, and gave `list_minclude`,
`list_diff` and `list_inter` that guard, and the proofs were not built
again (logos's CI builds a sample of the rules only). cvc5/logos#541
(`f27ef6c1`) fixes the proofs, with no definition changed; pathos pins it.

**logos `0302791e` did not build either** (found 2026-12-03). cvc5/logos#542
changed what `cmdTranslationOk` of a step unfolds to, and modules that
took its parts the old way failed, with `Cpc.Proofs.Checker`: 34 in the
errors printed (`ResolutionSupport` and 33 rules), 47 changed by the fix.
logos's CI built a sample of the rules only (it builds them all since
cvc5/logos#544). pathos's
Proofs run found it, once `scripts/logos-proofs-build` printed Lean's errors
of a failed step. cvc5/logos#543 (`94cf461e`) fixes the proofs, with no
definition changed; pathos pins it.

## What was missing for the theorem, and an estimate

### What is missing for the theorem

Nothing, for the checker: the theorem is proved for CpcMini and for the
full CPC, unconditionally, under the trust above. The items this section
listed (the runtime, `Rep` for every embedded type, every program, the
`norm` lemmas, the top) are done: every program of both calculi has a
generated proof whose spec is exact (`Represents.rep` of logos's result,
with no `norm`), and the runtime that the proofs reach is proved, or
assumed in `Trusted.lean` and listed in `axioms-allowed.txt`.

What the theorem does not cover is its boundary, by decision: the front
end (tested, not verified), `front.rs`'s thread, and termination.

### An estimate

What was estimated here (the runtime by hand, the generator and the tactic,
logos's side) is done. The last piece, the top-level theorem for CPC, was
estimated at 800 to 1,200 lines and one to four sessions, the spread being
whether the 617 rules' masks could be checked by enumeration. They could, in
seconds (`mask_agrees`), and pathos's side took about 1,100 lines
(`TopArgs`, `Masks`, `TopCore`, `Top`, `PathosProofsCpc/Masks.lean`) and
one session. What it costs beyond that is machine time: logos's proof of
CPC's rules, built once per logos revision.

Since cvc5/ethos#302 the masks are generated and proved like any program,
and the hand-written part shrank: `TopArgs`, `Masks` and
`PathosProofsCpc/Masks.lean` (767 lines, with what `TopCore` had of the masks: about 880) are gone, and `TopCore` reads
`$eo_translatable_proof`'s result as logos's side conditions in about 70
lines, one source for both calculi.
