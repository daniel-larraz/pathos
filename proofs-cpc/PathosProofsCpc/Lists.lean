module
public import CpcChecker
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.SmtEval
import all Cpc.SmtEval
public import PathosProofs.Runtime.Lists
public import PathosProofs.Runtime.Numbers
public import PathosProofs.Runtime.Builtins
public import PathosProofsCpc.Counts
public import PathosProofsCpc.ListsLeft

/-!
# CPC's list builtins (CPC only)

The list builtins that CpcMini's logos does not define, on the model of
`eo::cons` (PathosProofs/Runtime/Lists.lean): the runtime takes a list of
`f` apart (`list_parts`) and builds one (`list_build`); logos's function is
stated on the list given by its end (`eoList`).

`NilApply xf`: an application of two arguments is no nil of `xf`, which
logos decides `false`. It holds of most operators, but not of every one:
CPC's nil test of `@@TypedList_cons` is stuck, not `false`, on what is not
its nil, so logos's `eo::list_singleton_elim` of such a list of two or more
elements is stuck where the runtime (as Ethos) gives the list.
-/

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result

/-- An application of two arguments is no nil of `xf`, by logos's test. -/
def NilApply (xf : Eo.Term) : Prop :=
  ∀ g c d, Eo.__eo_is_list_nil xf (Eo.Term.Apply (Eo.Term.Apply g c) d) = Eo.Term.Boolean false

/-- `NilApply` of an operator constant: logos's test, by evaluation. -/
macro "nil_apply_tac" : tactic =>
  `(tactic| first
    | (intro _ _ _; rfl)
    | (intro g c d; simp [Eo.__eo_is_list_nil, eo_list_nil]))

theorem Store.builtin_spec_list_singleton_elim (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b : Term} {xf xa : Eo.Term} (hargs : args.val = [a, b])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) (hap : NilApply xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListSingletonElim args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_singleton_elim xf xa)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListSingletonElim 2#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_singleton_elim Eo.Term.Stuck xa = Eo.Term.Stuck := by
        simp [Eo.__eo_list_singleton_elim, Eo.__eo_is_list, Eo.__eo_requires,
          SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_singleton_elim xf Eo.Term.Stuck = Eo.Term.Stuck := by
        simp [Eo.__eo_list_singleton_elim, Eo.__eo_is_list, Eo.__eo_requires,
          SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_singleton_elim xf xa = Eo.Term.Stuck := by
          rw [show Eo.__eo_list_singleton_elim xf xa = Eo.__eo_requires (Eo.__eo_is_list xf xa)
            (Eo.Term.Boolean true) (Eo.__eo_list_singleton_elim_2 xa) from rfl]
          rw [hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hl : Eo.__eo_is_list xf xa = Eo.Term.Boolean true := by
          rw [hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]; simp [hn]
        have hval : Eo.__eo_list_singleton_elim xf xa = Eo.__eo_list_singleton_elim_2 xa := by
          rw [show Eo.__eo_list_singleton_elim xf xa = Eo.__eo_requires (Eo.__eo_is_list xf xa)
              (Eo.Term.Boolean true) (Eo.__eo_list_singleton_elim_2 xa) from rfl]
          simp [hl, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        rw [hval]
        have hlen' := hys.length_eq
        rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩
        · -- no element: the list is its nil
          have hz : tail.val.length = 0 := by simpa using hlen'
          have hi : ¬ (alloc.vec.Vec.len tail = 1#usize) := by
            intro h; have := congrArg UScalar.val h; simp [alloc.vec.Vec.len] at this; omega
          show (if alloc.vec.Vec.len tail = 1#usize then _ else _) ⦃ r s' => _ ⦄div
          simp only [hi, ite_false, WP.dspec_ok, WP.uncurry'_pair]
          refine ⟨hinv1, hg1, ?_⟩
          have hna := is_list_nil_not_apply hn
          have : Eo.__eo_list_singleton_elim_2 xa = xa := by
            rw [hxl]; simp only [eoList]
            unfold Eo.__eo_list_singleton_elim_2; split <;> simp_all
          rw [this]; exact Represents.grows hb hg1
        · -- one element: it
          have hi : alloc.vec.Vec.len tail = 1#usize := by
            apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len]; simpa using hlen'
          show (if alloc.vec.Vec.len tail = 1#usize then _ else _) ⦃ r s' => _ ⦄div
          simp only [hi, ite_true]
          generalize hvl : tail.val = l at hys
          cases hys with
          | cons hy hrest' =>
            cases hrest'
            rename_i t0
            have hidx : alloc.vec.Vec.index_usize tail 0#usize = ok t0 := by
              simp [alloc.vec.Vec.index_usize, hvl]
            simp only [hidx, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv1, hg1, ?_⟩
            have : Eo.__eo_list_singleton_elim_2 xa = y := by
              rw [hxl]; simp [eoList, Eo.__eo_list_singleton_elim_2, hn, Eo.__eo_ite,
                SmtEval.native_ite, Eo.native_teq]
            rw [this]; exact hy
        · -- two or more: the list itself
          have hi : ¬ (alloc.vec.Vec.len tail = 1#usize) := by
            intro h
            have h1 : tail.val.length = 1 := by
              have := congrArg UScalar.val h; simpa [alloc.vec.Vec.len] using this
            simp at hlen'; omega
          show (if alloc.vec.Vec.len tail = 1#usize then _ else _) ⦃ r s' => _ ⦄div
          simp only [hi, ite_false, WP.dspec_ok, WP.uncurry'_pair]
          refine ⟨hinv1, hg1, ?_⟩
          have : Eo.__eo_list_singleton_elim_2 xa = xa := by
            have h2 := hap xf y2 (eoList xf xr ys)
            rw [hxl]; simp [eoList, Eo.__eo_list_singleton_elim_2, h2, Eo.__eo_ite,
              SmtEval.native_ite, Eo.native_teq]
          rw [this]; exact Represents.grows hb hg1

/-! ## `eo::list_singleton_intro`

The runtime gives the term when it is a list of `f`, and otherwise builds
`(f a) nil` from `f`'s nil at the term's type (`list_nil_for`:
`$eo_typeof`, then `$eo_nil`). logos also requires that the nil be a list
of `f`, which the runtime does not test: `NilSelf xf` says it is, where it
is not stuck (bvmul's nil at width 0 failed its own test until logos
a6b896b5). -/

/-- The nil of `xf` at any type, where it is not stuck, passes `xf`'s nil
test. -/
def NilSelf (xf : Eo.Term) : Prop :=
  ∀ T, Eo.__eo_nil xf T ≠ Eo.Term.Stuck →
    Eo.__eo_is_list_nil xf (Eo.__eo_nil xf T) = Eo.Term.Boolean true

/-- What `$eo_typeof` is proved to compute. -/
def TypeofSpec (n : Nat) : Prop :=
  ∀ (s : Store) (a0 : Term) (x_a0 : Eo.Term), s.Inv → Platform64 → s.remaining ≤ n →
    Represents.rep s a0 x_a0 →
    generated.part0.eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_typeof x_a0)
      | core.result.Result.Err _ => True ⦄div

/-- What `$eo_nil` is proved to compute. -/
def NilSpec (n : Nat) : Prop :=
  ∀ (s : Store) (a0 a1 : Term) (x_a0 x_a1 : Eo.Term), s.Inv → Platform64 → s.remaining ≤ n →
    Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
    generated.part0.eo__24eo_5fnil s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_nil x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div

theorem list_singleton_intro_list {xf xa : Eo.Term}
    (hl : Eo.__eo_is_list xf xa = Eo.Term.Boolean true) :
    Eo.__eo_list_singleton_intro xf xa = xa := by
  simp [Eo.__eo_list_singleton_intro, hl, Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq]

theorem list_singleton_intro_build {xf xa : Eo.Term} (hself : NilSelf xf)
    (hl : Eo.__eo_is_list xf xa = Eo.Term.Boolean false) :
    Eo.__eo_list_singleton_intro xf xa =
      Eo.__eo_mk_apply (Eo.Term.Apply xf xa) (Eo.__eo_nil xf (Eo.__eo_typeof xa)) := by
  have hxf : xf ≠ Eo.Term.Stuck := by
    intro h; subst h; simp [Eo.__eo_is_list] at hl
  simp only [Eo.__eo_list_singleton_intro, hl, Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq]
  by_cases hz : Eo.__eo_nil xf (Eo.__eo_typeof xa) = Eo.Term.Stuck
  · rw [hz]
    simp [Eo.__eo_is_list, Eo.__eo_requires, Eo.__eo_mk_apply, SmtEval.native_ite,
      Eo.native_teq]
  · have hn := hself _ hz
    have hil : Eo.__eo_is_list xf (Eo.__eo_nil xf (Eo.__eo_typeof xa)) = Eo.Term.Boolean true := by
      have := is_list_eoList (xr := Eo.__eo_nil xf (Eo.__eo_typeof xa)) [] hxf
        (by simpa [eoList] using hz) (fun a b => is_list_nil_not_apply hn xf a b)
      simpa [eoList, hn] using this
    simp [hil, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]

open Lean Meta Elab Tactic in
/-- Runs a tactic on the main goal in an empty local context, where the goal
mentions no local: a generated proof's context holds many hypotheses, which
`simp_all` would work on (and run out of heartbeats) for a goal that needs
none of them. -/
elab "without_context " t:tactic : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar || ty.hasMVar then
    throwError "without_context: the goal mentions a local or a metavariable"
  let m ← mkFreshExprMVarAt {} {} ty
  let gs ← Tactic.run m.mvarId! (evalTactic t)
  unless gs.isEmpty do throwError "without_context: goals remain"
  g.assign m
  replaceMainGoal []

/-- `NilSelf` of `str.++`, whose nil test takes `(seq.empty T)` only where
`T` is not `String` (logos#524 experiment, patch (B)). -/
theorem nil_self_str_concat : NilSelf (Eo.Term.UOp Eo.UserOp.str_concat) := by
  intro T hT
  by_cases hs : ∃ U, T = Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) U
  · obtain ⟨U, rfl⟩ := hs
    by_cases hU : U = Eo.Term.UOp Eo.UserOp.Char
    · subst hU
      simp [Eo.__eo_nil, Eo.__eo_nil_str_concat, Eo.__seq_empty, Eo.__eo_is_list_nil,
        Eo.__eo_is_list_nil_str_concat, Eo.__eo_eq, Eo.native_teq]
    · have hse : Eo.__seq_empty (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) U) =
          Eo.Term.UOp1 Eo.UserOp1.seq_empty (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) U) := by
        unfold Eo.__seq_empty; split <;> simp_all
      simp [Eo.__eo_nil, Eo.__eo_nil_str_concat, hse, Eo.__eo_is_list_nil,
        Eo.__eo_is_list_nil_str_concat]
  · exfalso; apply hT
    unfold Eo.__eo_nil Eo.__eo_nil_str_concat
    split <;> (try split) <;> simp_all

/-- `NilSelf` of an operator constant, by evaluation, away from the
context. -/
macro "nil_self_tac" : tactic =>
  `(tactic| first | exact nil_self_str_concat | without_context (intro T hT; revert hT; unfold Eo.__eo_nil; (repeat' split) <;>
      (try simp only [Eo.__eo_is_list_nil, eo_list_nil, Eo.__eo_nil_str_concat,
        Eo.__seq_empty]) <;>
      (repeat' split) <;> simp_all))

/-- `nil_self_tac` in a context of hypotheses it does not need. -/
example (_h : ∀ x : Eo.Term, x = x) : NilSelf (Eo.Term.UOp Eo.UserOp.str_concat) := by
  nil_self_tac

theorem list_nil_for_spec (n : Nat) (htyp : TypeofSpec n) (hnl : NilSpec n) (s : Store)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh : Term} {xf xa : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) :
    generated.part0.Store.list_nil_for s fh xh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_nil xf (Eo.__eo_typeof xa))
      | core.result.Result.Err _ => True ⦄div := by
  unfold TypeofSpec at htyp
  unfold NilSpec at hnl
  unfold generated.part0.Store.list_nil_for
  step with htyp s xh xa hinv h64 hrem hx as ⟨r1, s1, hinv1, hg1, hr1⟩
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok ty =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with hnl s1 fh ty xf _ hinv1 h64 (hg1.rem hrem) (Represents.grows hf hg1) hr1
      as ⟨r2, s2, hinv2, hg2, hr2⟩
    exact ⟨hinv2, hg1.trans hg2, hr2⟩

/-- One node of a list of `f` onto a tail that may be stuck: logos's guarded
application `(f e) tail`. -/
theorem list_cons_mk_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) {fh eh th : Term}
    {xf xe xt : Eo.Term} (hf : s.Rep fh xf) (he : s.Rep eh xe) (ht : s.Rep th xt)
    (hnf : xf ≠ Eo.Term.Stuck) (hne : xe ≠ Eo.Term.Stuck) :
    generated.part0.Store.list_cons s fh false eh th ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_mk_apply (Eo.Term.Apply xf xe) xt)
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.list_cons
  simp only [Bool.false_eq_true, ite_false]
  step with Store.apply_rep s fh eh xf xe hinv h64 hf he hnf hne as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok g =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    apply WP.dspec_mono (Store.apply_mk_rep s1 g th _ xt hinv1 h64 hr (Represents.grows ht hg1))
    rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
    exact ⟨hinv2, hg1.trans hg2, hr2⟩

/-- `list_build` of one element onto a nil that may be stuck: logos's guarded
application `(f e) nil`. -/
theorem list_build_one_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) {fh eh nh : Term}
    {xf xe xn : Eo.Term} (elems : Slice Term) (hel : elems.val = [eh])
    (hf : s.Rep fh xf) (he : s.Rep eh xe) (hn : s.Rep nh xn)
    (hnf : xf ≠ Eo.Term.Stuck) (hne : xe ≠ Eo.Term.Stuck) (hleft : NotLeftNested xf) :
    generated.part0.Store.list_build s fh elems nh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_mk_apply (Eo.Term.Apply xf xe) xn)
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.list_build
  rw [is_left_assoc_false s hf hleft]
  simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hl1 : Slice.len elems = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hel]
  rw [hl1]
  unfold generated.part0.Store.list_build_loop
  have hpos : (1#usize : Std.Usize) > 0#usize := by decide
  simp only [hpos, ite_true]
  have h0 : Slice.index_usize elems 0#usize = ok eh := by simp [Slice.index_usize, hel]
  step as ⟨i1, hi1⟩
  have hi0 : i1 = 0#usize := by apply UScalar.eq_of_val_eq; simp at hi1 ⊢; omega
  subst hi0
  simp only [h0, Std.bind_ok]
  step with list_cons_mk_spec s hinv h64 hf he hn hnf hne as ⟨r2, s2, hinv2, hg2, hr2⟩
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv2, hg2⟩
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    unfold generated.part0.Store.list_build_loop
    have hz : ¬ ((0#usize : Std.Usize) > 0#usize) := by decide
    simp only [hz, ite_false, WP.dspec_ok, WP.uncurry'_pair]
    exact ⟨hinv2, hg2, hr2⟩

theorem Store.builtin_spec_list_singleton_intro (n : Nat) (hnil : IsListNilSpec n)
    (htyp : TypeofSpec n) (hnl : NilSpec n) (s : Store)
    (args : Slice Term) {a b : Term} {xf xa : Eo.Term} (hargs : args.val = [a, b])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) (hself : NilSelf xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListSingletonIntro args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_singleton_intro xf xa)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListSingletonIntro 2#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_singleton_intro Eo.Term.Stuck xa = Eo.Term.Stuck := by
        simp [Eo.__eo_list_singleton_intro, Eo.__eo_is_list, Eo.__eo_ite,
          SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_singleton_intro xf Eo.Term.Stuck = Eo.Term.Stuck := by
        simp [Eo.__eo_list_singleton_intro, Eo.__eo_is_list, Eo.__eo_ite,
          SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        show (ok (core.result.Result.Ok b, s1) : Result _) ⦃ r s' => _ ⦄div
        simp only [WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have hl : Eo.__eo_is_list xf xa = Eo.Term.Boolean true := by
          rw [hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]; simp [hn]
        rw [list_singleton_intro_list hl]; exact Represents.grows hb hg1
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        have hl : Eo.__eo_is_list xf xa = Eo.Term.Boolean false := by
          rw [hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]; simp [hn]
        rw [list_singleton_intro_build hself hl]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with list_nil_for_spec n htyp hnl s1 hinv1 h64 (hg1.rem hrem)
          (Represents.grows ha hg1) (Represents.grows hb hg1) as ⟨r2, s2, hinv2, hg2, hr2⟩
        cases r2 with
        | Err e =>
          simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hinv2, hg1.trans hg2⟩
        | Ok z =>
          simp only [Std.bind_ok, lift]
          apply WP.dspec_mono (list_build_one_spec s2 hinv2 h64 _ (by simp)
            (Represents.grows ha (hg1.trans hg2)) (Represents.grows hb (hg1.trans hg2)) hr2
            hxf hxa hleft)
          rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
          exact ⟨hinv3, (hg1.trans hg2).trans hg3, hr3⟩

/-! ## `eo::list_concat` -/

theorem eoList_ne_stuck {xf e : Eo.Term} (he : e ≠ Eo.Term.Stuck) :
    ∀ xs, eoList xf e xs ≠ Eo.Term.Stuck
  | [] => he
  | _ :: _ => by simp [eoList]

/-- logos's `list_concat_rec` puts the elements of the first list before
the second, whole. -/
theorem concat_rec_eoList {xf xr b : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck)
    (hb : b ≠ Eo.Term.Stuck) :
    ∀ xs, Eo.__eo_list_concat_rec (eoList xf xr xs) b = eoList xf b xs := by
  intro xs
  induction xs with
  | nil =>
    simp only [eoList]
    unfold Eo.__eo_list_concat_rec
    split <;> simp_all
  | cons x xs ih =>
    simp only [eoList]
    rw [Eo.__eo_list_concat_rec.eq_def]
    simp [ih, Eo.__eo_mk_apply, eoList_ne_stuck hb]

/-- logos's walk to the nil stops at a nil (here, before `eo::list_concat`). -/
theorem get_nil_rec_at_nil {xf xr : Eo.Term} (hn : Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true)
    (hxr : xr ≠ Eo.Term.Stuck) : Eo.__eo_get_nil_rec xf xr = xr := by
  have hna := is_list_nil_not_apply hn
  have hxf : xf ≠ Eo.Term.Stuck := by
    intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
  unfold Eo.__eo_get_nil_rec
  split <;> simp_all [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]

/-- `eo::eq` of two terms that are not stuck. -/
theorem eo_eq_of_ne_stuck {x y : Eo.Term} (hx : x ≠ Eo.Term.Stuck) (hy : y ≠ Eo.Term.Stuck) :
    Eo.__eo_eq x y = Eo.Term.Boolean (decide (x = y)) := by
  unfold Eo.__eo_eq
  split <;> simp_all [Eo.native_teq, eq_comm]

/-- A term of `f` that logos's walk to the nil ends at is a list of `f`. -/
theorem is_list_of_nil_ne {f x : Eo.Term} (h : Eo.__eo_get_nil_rec f x ≠ Eo.Term.Stuck) :
    Eo.__eo_is_list f x = Eo.Term.Boolean true := by
  have hf : f ≠ Eo.Term.Stuck := by intro e; subst e; exact h (by unfold Eo.__eo_get_nil_rec; rfl)
  have hx : x ≠ Eo.Term.Stuck := by
    intro e; subst e; exact h (by unfold Eo.__eo_get_nil_rec; split <;> simp_all)
  unfold Eo.__eo_is_list
  split
  · exact absurd rfl hf
  · exact absurd rfl hx
  · simp [Eo.__eo_is_ok, SmtEval.native_not, Eo.native_teq, h]

/-- One that it does not end at is not. -/
theorem is_list_of_nil_stuck {f x : Eo.Term} (h : Eo.__eo_get_nil_rec f x = Eo.Term.Stuck) :
    Eo.__eo_is_list f x ≠ Eo.Term.Boolean true := by
  unfold Eo.__eo_is_list
  split
  · nofun
  · nofun
  · simp [Eo.__eo_is_ok, SmtEval.native_not, Eo.native_teq, h]

/-- logos's requirement that two lists of `f` end in one nil (cvc5/logos#533,
the only one of `eo::list_concat`, `eo::list_diff` and `eo::list_inter`)
also requires that both are lists of `f`, as these did before. -/
theorem nil_eq_req (f a b r : Eo.Term) :
    Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec f a) (Eo.__eo_get_nil_rec f b))
      (Eo.Term.Boolean true) r =
    Eo.__eo_requires (Eo.__eo_is_list f a) (Eo.Term.Boolean true)
      (Eo.__eo_requires (Eo.__eo_is_list f b) (Eo.Term.Boolean true)
        (Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec f a) (Eo.__eo_get_nil_rec f b))
          (Eo.Term.Boolean true) r)) := by
  have heS : ∀ t, Eo.__eo_eq t Eo.Term.Stuck = Eo.Term.Stuck := by intro t; cases t <;> rfl
  by_cases ha : Eo.__eo_get_nil_rec f a = Eo.Term.Stuck
  · have h := is_list_of_nil_stuck ha
    rw [ha]
    simp [Eo.__eo_eq, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, h]
  by_cases hb : Eo.__eo_get_nil_rec f b = Eo.Term.Stuck
  · have h := is_list_of_nil_stuck hb
    rw [hb, heS]
    simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, h]
  simp [is_list_of_nil_ne ha, is_list_of_nil_ne hb, Eo.__eo_requires, SmtEval.native_ite,
    Eo.native_teq, SmtEval.native_not]

/-- logos's `eo::list_concat` on two lists of `f`, given by their ends: the
lists must end in one nil. -/
theorem eo_list_concat_eoList {xf xr yr : Eo.Term} (xs ys : List Eo.Term)
    (hnf : xf ≠ Eo.Term.Stuck)
    (hnx : eoList xf xr xs ≠ Eo.Term.Stuck) (hny : eoList xf yr ys ≠ Eo.Term.Stuck)
    (hendx : ∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b)
    (hendy : ∀ a b, yr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) :
    Eo.__eo_list_concat xf (eoList xf xr xs) (eoList xf yr ys) =
      if Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧
          Eo.__eo_is_list_nil xf yr = Eo.Term.Boolean true ∧ xr = yr then
        eoList xf (eoList xf yr ys) xs
      else Eo.Term.Stuck := by
  rw [show Eo.__eo_list_concat xf (eoList xf xr xs) (eoList xf yr ys) = _ from
    nil_eq_req xf (eoList xf xr xs) (eoList xf yr ys) _]
  rw [is_list_eoList xs hnf hnx hendx, is_list_eoList ys hnf hny hendy]
  by_cases hx : Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true
  · by_cases hy : Eo.__eo_is_list_nil xf yr = Eo.Term.Boolean true
    · have hxr : xr ≠ Eo.Term.Stuck := by
        intro h; subst h; revert hx; unfold Eo.__eo_is_list_nil; split <;> simp_all
      have hyr : yr ≠ Eo.Term.Stuck := by
        intro h; subst h; revert hy; unfold Eo.__eo_is_list_nil; split <;> simp_all
      rw [get_nil_rec_eoList hnf xr xs, get_nil_rec_eoList hnf yr ys, get_nil_rec_at_nil hx hxr,
        get_nil_rec_at_nil hy hyr, eo_eq_of_ne_stuck hxr hyr,
        concat_rec_eoList (is_list_nil_not_apply hx) hxr hny xs]
      by_cases hxy : xr = yr
      · simp [hy, hxy, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq,
          SmtEval.native_not]
      · simp [hx, hy, hxy, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq,
          SmtEval.native_not]
    · simp [hx, hy, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
  · simp [hx, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]

/-- logos's requirement that two terms end in one nil of `f` (cvc5/logos#533)
fails, whatever it guards, where one of them is not a list of `f`. -/
theorem nil_eq_req_not_list {f a b : Eo.Term}
    (h : Eo.__eo_is_list f a ≠ Eo.Term.Boolean true ∨ Eo.__eo_is_list f b ≠ Eo.Term.Boolean true)
    (r : Eo.Term) :
    Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec f a) (Eo.__eo_get_nil_rec f b))
      (Eo.Term.Boolean true) r = Eo.Term.Stuck := by
  rw [nil_eq_req]
  rcases h with h | h
  · simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, h]
  · by_cases h1 : Eo.__eo_is_list f a = Eo.Term.Boolean true
    · simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, h, h1]
    · simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, h1]

/-- `list_pair`: the elements of two lists of `f` that end in one nil, and
that nil; where they do not, logos's requirement that they end in one nil
(that of `eo::list_diff`, `eo::list_inter` and `eo::list_minclude`) fails,
whatever it guards. -/
theorem list_pair_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh yh : Term} {xf xa xb : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) (hy : s.Rep yh xb)
    (hxf : xf ≠ Eo.Term.Stuck) (hxa : xa ≠ Eo.Term.Stuck) (hxb : xb ≠ Eo.Term.Stuck)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.list_pair s fh xh yh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (xsh, ysh, nilh)) =>
        ∃ xs ys xr, List.Forall₂ s'.Rep xsh.val xs ∧ List.Forall₂ s'.Rep ysh.val ys ∧
          s'.Rep nilh xr ∧ xa = eoList xf xr xs ∧ xb = eoList xf xr ys ∧
          (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧
          xsh.val.length < 2 ^ 32 ∧ ysh.val.length < 2 ^ 32
      | core.result.Result.Ok none =>
        ∀ r, Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf xa) (Eo.__eo_get_nil_rec xf xb))
          (Eo.Term.Boolean true) r = Eo.Term.Stuck
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.list_pair
  step with list_parts_spec n hnil s hinv h64 hrem hf hx hleft as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok o =>
    cases o with
    | none =>
      obtain ⟨xs, xr, hxl, hend, hn⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv1, hg1, nil_eq_req_not_list (Or.inl ?_)⟩
      rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend]
      simp [hn]
    | some p =>
      obtain ⟨xsh, xrh⟩ := p
      obtain ⟨xs, xr, hxs, hxrh, hxl, hendx, hnx, hszx⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with list_parts_spec n hnil s1 hinv1 h64 (hg1.rem hrem) (Represents.grows hf hg1)
        (Represents.grows hy hg1) hleft as ⟨r2, s2, hinv2, hg2, hr2⟩
      cases r2 with
      | Err e =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hinv2, hg1.trans hg2⟩
      | Ok o2 =>
        cases o2 with
        | none =>
          obtain ⟨ys, yr, hyl, hendy, hny⟩ := hr2
          simp only [Std.bind_ok, WP.dspec_ok,
            WP.uncurry'_pair]
          refine ⟨hinv2, hg1.trans hg2, nil_eq_req_not_list (Or.inr ?_)⟩
          rw [hyl, is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hendy]
          simp [hny]
        | some p2 =>
          obtain ⟨ysh, yrh⟩ := p2
          obtain ⟨ys, yr, hys, hyrh, hyl, hendy, hny, hszy⟩ := hr2
          simp only [Std.bind_ok, term_ne]
          have hxrh2 := Represents.grows hxrh hg2
          have hmax := hinv.table.hmax
          have hmax1 := hinv1.table.hmax
          have hn0 : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          have hn1 : s1.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          by_cases hq : yrh = xrh
          · have hxy : yr = xr := (Represents.eq_iff hinv2 hyrh hxrh2).mp hq
            subst hxy
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, xs, ys, yr,
              hxs.imp (fun {_ _} h => Represents.grows h hg2), hys, hxrh2, hxl, hyl, hendx, hnx,
              ?_, ?_⟩
            · simp only [alloc.vec.Vec.length] at hszx; scalar_tac
            · simp only [alloc.vec.Vec.length] at hszy; scalar_tac
          · have hne : yr ≠ xr := fun h => hq ((Represents.eq_iff hinv2 hyrh hxrh2).mpr h)
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_false, Bool.not_false, ite_true, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, fun r => ?_⟩
            have hxr : xr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hnx; unfold Eo.__eo_is_list_nil; split <;> simp_all
            have hyr : yr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hny; unfold Eo.__eo_is_list_nil; split <;> simp_all
            rw [hxl, hyl, get_nil_rec_eoList hxf xr xs, get_nil_rec_eoList hxf yr ys,
              get_nil_rec_at_nil hnx hxr, get_nil_rec_at_nil hny hyr, eo_eq_of_ne_stuck hxr hyr]
            simp [Ne.symm hne, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]

/-- The walk of `list_matches` down a list of `f`, from `lh` on: the
handles of the elements walked (`yall`), of which the ones that pair off
with what is left of the multiset `R` are added to `out`, and where the
applications of `f` end. -/
theorem list_matches_loop_spec (s : Store) (hinv : s.Inv) (h64 : Platform64) {fh : Term}
    {xf : Eo.Term} (hf : s.Rep fh xf) :
    ∀ (counts : table.TermCounts) (out : alloc.vec.Vec Term) (lh : Term) (count : Std.Usize)
      (more : Bool) (R : List Term) (xl : Eo.Term),
      TCList counts R → s.Rep lh xl → out.val.length ≤ count.val →
      count.val + lh.val < s.nodes.length + 1 →
      generated.part0.Store.list_matches_loop s fh false counts out lh count more ⦃ r =>
        match r with
        | core.result.Result.Ok (out', rest) =>
          ∃ yall ys xr, List.Forall₂ s.Rep yall ys ∧ out'.val = out.val ++ matchL R yall ∧
            s.Rep rest xr ∧ xl = eoList xf xr ys ∧
            (more = true → ∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
            (more = false → yall = [] ∧ rest = lh) ∧
            count.val + yall.length + rest.val < s.nodes.length + 1
        | core.result.Result.Err _ => True ⦄div := by
  apply generated.part0.Store.list_matches_loop.fixpoint_induct s fh false
    (motive := fun loop => ∀ (counts : table.TermCounts) (out : alloc.vec.Vec Term) (lh : Term)
      (count : Std.Usize) (more : Bool) (R : List Term) (xl : Eo.Term),
      TCList counts R → s.Rep lh xl → out.val.length ≤ count.val →
      count.val + lh.val < s.nodes.length + 1 →
      loop counts out lh count more ⦃ r =>
        match r with
        | core.result.Result.Ok (out', rest) =>
          ∃ yall ys xr, List.Forall₂ s.Rep yall ys ∧ out'.val = out.val ++ matchL R yall ∧
            s.Rep rest xr ∧ xl = eoList xf xr ys ∧
            (more = true → ∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
            (more = false → yall = [] ∧ rest = lh) ∧
            count.val + yall.length + rest.val < s.nodes.length + 1
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih counts out lh count more R xl hTL hl hoc hsz
    simp only
    split
    · rename_i hmore
      subst hmore
      step with list_step_spec s hinv hf hl count as ⟨r, hr⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok o =>
        cases o with
        | none =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          apply WP.dspec_mono (ih counts out lh count false R xl hTL hl hoc hsz)
          rintro (⟨out', rest⟩ | e) h
          · obtain ⟨yall, ys, xr, h1, h2, h3, h4, _, h6, h7⟩ := h
            obtain ⟨rfl, rfl⟩ := h6 rfl
            cases h1
            refine ⟨[], [], xr, List.Forall₂.nil, h2, h3, h4, ?_, ?_, h7⟩
            · intro a b e
              have hr' : ∀ xa xb, xl ≠ Eo.Term.Apply (Eo.Term.Apply xf xa) xb := hr
              exact hr' a b (by rw [h4]; exact e)
            · intro h; exact absurd h (by decide)
          · trivial
        | some p =>
          obtain ⟨a, b⟩ := p
          obtain ⟨xa, xb, hxl, ha, hb, hblt⟩ := hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          step with take_one_spec counts hTL a as ⟨found, c1, hfound, hc1⟩
          have hmax := hinv.table.hmax
          have h40 : (2 : Nat) ^ 40 ≤ Usize.max := h64
          have hn32 : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          have hcap : count.val + 1 ≤ Usize.max := by
            simp only [alloc.vec.Vec.length] at hmax hsz; omega
          by_cases hf' : found = true
          · have haR : a ∈ R := by simpa [hf'] using hfound
            simp only [hf', ite_true]
            have hcap2 : out.val.length < Usize.max := by omega
            step with alloc.vec.Vec.push_spec out a hcap2 as ⟨out1, hout1⟩
            step as ⟨count1, hc1v⟩
            have hoc1 : out1.val.length ≤ count1.val := by rw [hout1]; simp; omega
            have hsz1 : count1.val + b.val < s.nodes.length + 1 := by omega
            apply WP.dspec_mono (ih c1 out1 b count1 true (R.erase a) xb hc1 hb hoc1 hsz1)
            rintro (⟨out', rest⟩ | e) h
            · obtain ⟨yall, ys, xr, h1, h2, h3, h4, h5, _, h7⟩ := h
              refine ⟨a :: yall, xa :: ys, xr, List.Forall₂.cons ha h1, ?_, h3,
                by rw [hxl, h4]; rfl, h5 rfl, ?_, ?_⟩
              · rw [h2, hout1]; simp [matchL, haR]
              · intro h; exact absurd h (by decide)
              · simp only [List.length_cons]; omega
            · trivial
          · have haR : a ∉ R := by
              intro e; apply hf'; rw [hfound]; simpa using e
            have hfalse : found = false := by simpa using hf'
            simp only [hfalse, Bool.false_eq_true, ite_false, Std.bind_ok]
            step as ⟨count1, hc1v⟩
            have hoc1 : out.val.length ≤ count1.val := by omega
            have hsz1 : count1.val + b.val < s.nodes.length + 1 := by omega
            have hR : R.erase a = R := List.erase_of_not_mem haR
            rw [hR] at hc1
            apply WP.dspec_mono (ih c1 out b count1 true R xb hc1 hb hoc1 hsz1)
            rintro (⟨out', rest⟩ | e) h
            · obtain ⟨yall, ys, xr, h1, h2, h3, h4, h5, _, h7⟩ := h
              refine ⟨a :: yall, xa :: ys, xr, List.Forall₂.cons ha h1, ?_, h3,
                by rw [hxl, h4]; rfl, h5 rfl, ?_, ?_⟩
              · rw [h2]; simp [matchL, haR]
              · intro h; exact absurd h (by decide)
              · simp only [List.length_cons]; omega
            · trivial
    · rename_i hmore
      simp only [WP.dspec_ok]
      refine ⟨[], [], xl, List.Forall₂.nil, by simp [matchL], hl, rfl,
        fun h => absurd h hmore, ?_, ?_⟩
      · simp
      · simpa using hsz

/-- `list_parts_matching`: of a list of `f` that ends at a nil of `f`, the
elements that pair off with one of `xs` (`matchL` of `xs` and the handles
of all its elements, `yall`), and its nil; nothing where it ends
elsewhere. -/
theorem list_parts_matching_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh lh : Term} {xf xl : Eo.Term}
    (hf : s.Rep fh xf) (hl : s.Rep lh xl) (hleft : NotLeftNested xf) (xs : Slice Term)
    (hxs : xs.length < 2 ^ 32) :
    generated.part0.Store.list_parts_matching s fh lh xs ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (out, rest)) =>
        ∃ yall ys xr, List.Forall₂ s'.Rep yall ys ∧ out.val = matchL xs.val yall ∧
          s'.Rep rest xr ∧ xl = eoList xf xr ys ∧
          (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧ yall.length ≤ s.nodes.length
      | core.result.Result.Ok none =>
        ∃ ys xr, xl = eoList xf xr ys ∧ (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr ≠ Eo.Term.Boolean true
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.list_parts_matching
  rw [is_left_assoc_false s hf hleft]
  simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step with multiset_spec xs hxs h64 as ⟨tc, htc⟩
  unfold generated.part0.Store.list_matches
  have hsz : (0#usize : Std.Usize).val + lh.val < s.nodes.length + 1 := by
    have := hl.lt; simp only [alloc.vec.Vec.length] at this ⊢; simp; omega
  step with list_matches_loop_spec s hinv h64 hf tc (alloc.vec.Vec.new Term) lh 0#usize true
    xs.val xl htc.tclist hl (by simp [alloc.vec.Vec.new]) hsz as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok p =>
    obtain ⟨out, rest⟩ := p
    obtain ⟨yall, ys, xr, hys, hout, hrest, hxl, hend, _, hsz'⟩ := hr
    simp only [alloc.vec.Vec.new] at hout
    simp only
    step with hnil s fh rest xf xr hinv h64 hrem hf hrest as ⟨r2, s1, hinv1, hg1, hr2⟩
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok v =>
      simp only at hr2
      rcases Store.boolean_value_term hr2 with ⟨hv, hb⟩ | ⟨hv, hb⟩ | ⟨hv, hb⟩
      · simp only [hb, Std.bind_ok, ite_true, WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, yall, ys, xr, ?_, hout, Represents.grows hrest hg1, hxl, hend,
          hv, by simp only [alloc.vec.Vec.length] at hsz' ⊢; scalar_tac⟩
        exact hys.imp (fun {_ _} h => Represents.grows h hg1)
      · simp only [hb, Std.bind_ok, Bool.false_eq_true, ite_false, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, ys, xr, hxl, hend, by rw [hv]; simp⟩
      · simp only [hb, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv1, hg1, ys, xr, hxl, hend, hv true⟩

/-- `list_pair_matching`: the elements of a list of `f` and those of a
second list that pair off with them (`matchL` of the first's and all of
the second's, `yall`), where both end in one nil, with that nil; where they
do not, logos's requirement that they end in one nil fails, whatever it
guards (as `list_pair_spec`). -/
theorem list_pair_matching_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh yh : Term} {xf xa xb : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) (hy : s.Rep yh xb)
    (hxf : xf ≠ Eo.Term.Stuck) (hxa : xa ≠ Eo.Term.Stuck) (hxb : xb ≠ Eo.Term.Stuck)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.list_pair_matching s fh xh yh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (xsh, ysh, nilh)) =>
        ∃ xs ys xr yall, List.Forall₂ s'.Rep xsh.val xs ∧ List.Forall₂ s'.Rep yall ys ∧
          ysh.val = matchL xsh.val yall ∧
          s'.Rep nilh xr ∧ xa = eoList xf xr xs ∧ xb = eoList xf xr ys ∧
          (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧
          xsh.val.length < 2 ^ 32 ∧ ysh.val.length < 2 ^ 32
      | core.result.Result.Ok none =>
        ∀ r, Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf xa) (Eo.__eo_get_nil_rec xf xb))
          (Eo.Term.Boolean true) r = Eo.Term.Stuck
      | core.result.Result.Err _ => True ⦄div := by
  unfold generated.part0.Store.list_pair_matching
  step with list_parts_spec n hnil s hinv h64 hrem hf hx hleft as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok o =>
    cases o with
    | none =>
      obtain ⟨xs, xr, hxl, hend, hn⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv1, hg1, nil_eq_req_not_list (Or.inl ?_)⟩
      rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend]
      simp [hn]
    | some p =>
      obtain ⟨xsh, xrh⟩ := p
      obtain ⟨xs, xr, hxs, hxrh, hxl, hendx, hnx, hszx⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      have hmax := hinv.table.hmax
      have hn0 : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
      have hszx' : (alloc.vec.Vec.deref xsh).length < 2 ^ 32 := by
        simp [alloc.vec.Vec.deref, Slice.length]
        simp only [alloc.vec.Vec.length] at hszx hmax
        scalar_tac
      step with list_parts_matching_spec n hnil s1 hinv1 h64 (hg1.rem hrem)
        (Represents.grows hf hg1) (Represents.grows hy hg1) hleft (alloc.vec.Vec.deref xsh)
        hszx' as ⟨r2, s2, hinv2, hg2, hr2⟩
      cases r2 with
      | Err e =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hinv2, hg1.trans hg2⟩
      | Ok o2 =>
        cases o2 with
        | none =>
          obtain ⟨ys, yr, hyl, hendy, hny⟩ := hr2
          simp only [Std.bind_ok, WP.dspec_ok,
            WP.uncurry'_pair]
          refine ⟨hinv2, hg1.trans hg2, nil_eq_req_not_list (Or.inr ?_)⟩
          rw [hyl, is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hendy]
          simp [hny]
        | some p2 =>
          obtain ⟨ysh, yrh⟩ := p2
          obtain ⟨yall, ys, yr, hys, hysh, hyrh, hyl, hendy, hny, hszy⟩ := hr2
          simp only [Std.bind_ok, term_ne]
          have hxrh2 := Represents.grows hxrh hg2
          have hmax1 := hinv1.table.hmax
          have hn1 : s1.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          have hyshlen : ysh.val.length ≤ yall.length := by
            rw [hysh]; exact matchL_length_le _ _
          by_cases hq : yrh = xrh
          · have hxy : yr = xr := (Represents.eq_iff hinv2 hyrh hxrh2).mp hq
            subst hxy
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, xs, ys, yr, yall,
              hxs.imp (fun {_ _} h => Represents.grows h hg2), hys,
              by simpa [alloc.vec.Vec.deref] using hysh, hxrh2, hxl, hyl, hendx, hnx,
              ?_, ?_⟩
            · simp only [alloc.vec.Vec.length] at hszx; scalar_tac
            · simp only [alloc.vec.Vec.length] at hszy hmax1; scalar_tac
          · have hne : yr ≠ xr := fun h => hq ((Represents.eq_iff hinv2 hyrh hxrh2).mpr h)
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_false, Bool.not_false, ite_true, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, fun r => ?_⟩
            have hxr : xr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hnx; unfold Eo.__eo_is_list_nil; split <;> simp_all
            have hyr : yr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hny; unfold Eo.__eo_is_list_nil; split <;> simp_all
            rw [hxl, hyl, get_nil_rec_eoList hxf xr xs, get_nil_rec_eoList hxf yr ys,
              get_nil_rec_at_nil hnx hxr, get_nil_rec_at_nil hny hyr, eo_eq_of_ne_stuck hxr hyr]
            simp [Ne.symm hne, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]

/-- `list_pair` for `eo::list_meq`: the elements of two lists of `f` that
end in one nil, and that nil; where the lists do not end in one nil,
logos's `eo::list_meq` is stuck, since it requires the two nils to be one
(logos#533). -/
theorem list_pair_meq_spec (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh yh : Term} {xf xa xb : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) (hy : s.Rep yh xb)
    (hxf : xf ≠ Eo.Term.Stuck) (hxa : xa ≠ Eo.Term.Stuck) (_hxb : xb ≠ Eo.Term.Stuck)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.list_pair s fh xh yh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (xsh, ysh, nilh)) =>
        ∃ xs ys xr, List.Forall₂ s'.Rep xsh.val xs ∧ List.Forall₂ s'.Rep ysh.val ys ∧
          s'.Rep nilh xr ∧ xa = eoList xf xr xs ∧ xb = eoList xf xr ys ∧
          (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧
          xsh.val.length < 2 ^ 32 ∧ ysh.val.length < 2 ^ 32
      | core.result.Result.Ok none => Eo.__eo_list_meq xf xa xb = Eo.Term.Stuck
      | core.result.Result.Err _ => True ⦄div := by
  have hgs : ∀ y z, Eo.__eo_get_nil_rec xf y = Eo.Term.Stuck ∨
      Eo.__eo_get_nil_rec xf z = Eo.Term.Stuck → Eo.__eo_list_meq xf y z = Eo.Term.Stuck := by
    intro y z h
    show Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z)) _ _ = _
    have heS : ∀ a, Eo.__eo_eq a Eo.Term.Stuck = Eo.Term.Stuck := by intro a; cases a <;> rfl
    have hSe : ∀ a, Eo.__eo_eq Eo.Term.Stuck a = Eo.Term.Stuck := fun _ => rfl
    rcases h with h | h <;> rw [h] <;> simp [heS, hSe, Eo.__eo_requires, SmtEval.native_ite,
      Eo.native_teq]
  unfold generated.part0.Store.list_pair
  step with list_parts_spec n hnil s hinv h64 hrem hf hx hleft as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv1, hg1⟩
  | Ok o =>
    cases o with
    | none =>
      obtain ⟨xs, xr, hxl, hend, hn⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv1, hg1, ?_⟩
      apply hgs; left
      rw [hxl, get_nil_rec_eoList hxf, get_nil_rec_not_nil hxf hend hn]
    | some p =>
      obtain ⟨xsh, xrh⟩ := p
      obtain ⟨xs, xr, hxs, hxrh, hxl, hendx, hnx, hszx⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with list_parts_spec n hnil s1 hinv1 h64 (hg1.rem hrem) (Represents.grows hf hg1)
        (Represents.grows hy hg1) hleft as ⟨r2, s2, hinv2, hg2, hr2⟩
      cases r2 with
      | Err e =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hinv2, hg1.trans hg2⟩
      | Ok o2 =>
        have hlx : Eo.__eo_is_list xf xa = Eo.Term.Boolean true := by
          rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hendx]; simp [hnx]
        cases o2 with
        | none =>
          obtain ⟨ys, yr, hyl, hendy, hny⟩ := hr2
          simp only [Std.bind_ok, WP.dspec_ok,
            WP.uncurry'_pair]
          refine ⟨hinv2, hg1.trans hg2, ?_⟩
          apply hgs; right
          rw [hyl, get_nil_rec_eoList hxf, get_nil_rec_not_nil hxf hendy hny]
        | some p2 =>
          obtain ⟨ysh, yrh⟩ := p2
          obtain ⟨ys, yr, hys, hyrh, hyl, hendy, hny, hszy⟩ := hr2
          simp only [Std.bind_ok, term_ne]
          have hxrh2 := Represents.grows hxrh hg2
          have hmax := hinv.table.hmax
          have hmax1 := hinv1.table.hmax
          have hn0 : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          have hn1 : s1.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
          by_cases hq : yrh = xrh
          · have hxy : yr = xr := (Represents.eq_iff hinv2 hyrh hxrh2).mp hq
            subst hxy
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, xs, ys, yr,
              hxs.imp (fun {_ _} h => Represents.grows h hg2), hys, hxrh2, hxl, hyl, hendx, hnx,
              ?_, ?_⟩
            · simp only [alloc.vec.Vec.length] at hszx; scalar_tac
            · simp only [alloc.vec.Vec.length] at hszy; scalar_tac
          · have hne : yr ≠ xr := fun h => hq ((Represents.eq_iff hinv2 hyrh hxrh2).mpr h)
            show (if (!decide (yrh = xrh)) = true then ok (core.result.Result.Ok none, s2)
              else ok (core.result.Result.Ok (some (xsh, ysh, xrh)), s2)) ⦃ r s' => _ ⦄div
            simp only [hq, decide_false, Bool.not_false, ite_true, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, ?_⟩
            have hxr : xr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hnx; unfold Eo.__eo_is_list_nil; split <;> simp_all
            have hyr : yr ≠ Eo.Term.Stuck := by
              intro h; subst h; revert hny; unfold Eo.__eo_is_list_nil; split <;> simp_all
            show Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf xa)
              (Eo.__eo_get_nil_rec xf xb)) _ _ = _
            rw [hxl, hyl, get_nil_rec_eoList hxf, get_nil_rec_eoList hxf, get_nil_rec_at_nil hnx hxr,
              get_nil_rec_at_nil hny hyr, eo_eq_of_ne_stuck hxr hyr]
            simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, Ne.symm hne]


/-- `list_pair_meq_spec` for any operator: one that nests to the left
(`LeftOp`) has no lists, so no pair of them (`list_pair_left_spec`), and
`eo::list_meq` of it is stuck (`list_meq_left`). -/
theorem list_pair_meq_spec' (n : Nat) (hnil : IsListNilSpec n) (s : Store) (hinv : s.Inv)
    (h64 : Platform64) (hrem : s.remaining ≤ n) {fh xh yh : Term} {xf xa xb : Eo.Term}
    (hf : s.Rep fh xf) (hx : s.Rep xh xa) (hy : s.Rep yh xb)
    (hxf : xf ≠ Eo.Term.Stuck) (hxa : xa ≠ Eo.Term.Stuck) (hxb : xb ≠ Eo.Term.Stuck)
    (hlo : NotLeftNested xf ∨ LeftOp xf) :
    generated.part0.Store.list_pair s fh xh yh ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (xsh, ysh, nilh)) =>
        NotLeftNested xf ∧
        ∃ xs ys xr, List.Forall₂ s'.Rep xsh.val xs ∧ List.Forall₂ s'.Rep ysh.val ys ∧
          s'.Rep nilh xr ∧ xa = eoList xf xr xs ∧ xb = eoList xf xr ys ∧
          (∀ a b, xr ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) ∧
          Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true ∧
          xsh.val.length < 2 ^ 32 ∧ ysh.val.length < 2 ^ 32
      | core.result.Result.Ok none => Eo.__eo_list_meq xf xa xb = Eo.Term.Stuck
      | core.result.Result.Err _ => True ⦄div := by
  rcases hlo with hleft | hL
  · apply WP.dspec_mono (list_pair_meq_spec n hnil s hinv h64 hrem hf hx hy hxf hxa hxb hleft)
    rintro ⟨r, s'⟩ ⟨hi, hg, hr⟩
    refine ⟨hi, hg, ?_⟩
    match r, hr with
    | core.result.Result.Ok (some _), h => exact ⟨hleft, h⟩
    | core.result.Result.Ok none, h => exact h
    | core.result.Result.Err _, _ => trivial
  · apply WP.dspec_mono (list_pair_left_spec n hnil s hinv h64 hrem hf hx (yh := yh) hL)
    rintro ⟨r, s'⟩ ⟨hi, hg, hr⟩
    refine ⟨hi, hg, ?_⟩
    match r, hr with
    | core.result.Result.Ok (some _), h => exact h.elim
    | core.result.Result.Ok none, _ => exact list_meq_left hL _ _
    | core.result.Result.Err _, _ => trivial

/-- Two lists of `f` that are one term have the same elements and nil. -/
theorem eoList_inj2 {xf r r' : Eo.Term} (hr : ∀ a b, r ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b)
    (hr' : ∀ a b, r' ≠ Eo.Term.Apply (Eo.Term.Apply xf a) b) :
    ∀ l l' : List Eo.Term, eoList xf r l = eoList xf r' l' → l = l' ∧ r = r'
  | [], [] => fun h => ⟨rfl, h⟩
  | [], y :: l' => fun h => absurd h (hr _ _)
  | x :: l, [] => fun h => absurd h.symm (hr' _ _)
  | x :: l, y :: l' => fun h => by
    simp only [eoList, Eo.Term.Apply.injEq] at h
    obtain ⟨e, r⟩ := eoList_inj2 hr hr' l l' h.2
    exact ⟨by rw [h.1.2, e], r⟩

/-- `eo::list_concat` on handles of an operator and two terms:
logos's `__eo_list_concat`. -/
theorem Store.builtin_spec_list_concat (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListConcat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_concat xf xa xb)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListConcat 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hcat : ∀ y z, Eo.__eo_list_concat xf y z = Eo.__eo_requires (Eo.__eo_is_list xf y)
      (Eo.Term.Boolean true) (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true)
        (Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z))
          (Eo.Term.Boolean true) (Eo.__eo_list_concat_rec y z))) := fun y z => nil_eq_req xf y z _
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_concat Eo.Term.Stuck xa xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_concat xf Eo.Term.Stuck xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxb : xb = Eo.Term.Stuck
    · subst hxb
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_concat xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hcat]
        have h2 : Eo.__eo_is_list xf Eo.Term.Stuck = Eo.Term.Stuck := by
          unfold Eo.__eo_is_list; split <;> simp_all
        simp [h2, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxb, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_concat
    have hva : TermValid xa := Store.Rep.valid' hinv hb
    rw [is_left_assoc_false s ha hleft]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with list_nil_of_spec n hnil s hinv h64 hrem ha hb as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      simp only [Std.bind_ok]
      cases o with
      | none =>
        obtain ⟨xs, xr, hxl, hendx, hnx⟩ := hr
        simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have h : Eo.__eo_is_list xf xa ≠ Eo.Term.Boolean true := by
          rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hendx]
          simp [hnx]
        rw [show Eo.__eo_list_concat xf xa xb = Eo.Term.Stuck from
          nil_eq_req_not_list (Or.inl h) _]
        exact hinv1.rep_stuck
      | some nilh =>
        obtain ⟨xs, xr, hxl, hendx, hxrh, hnx⟩ := hr
        step with list_nil_of_spec n hnil s1 hinv1 h64 (hg1.rem hrem) (Represents.grows ha hg1)
          (Represents.grows hc hg1) as ⟨r2, s2, hinv2, hg2, hr2⟩
        cases r2 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hinv2, hg1.trans hg2⟩
        | Ok o2 =>
          simp only [Std.bind_ok]
          cases o2 with
          | none =>
            obtain ⟨ys, yr, hyl, hendy, hny⟩ := hr2
            simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv2, hg1.trans hg2, ?_⟩
            have h : Eo.__eo_is_list xf xb ≠ Eo.Term.Boolean true := by
              rw [hyl, is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hendy]
              simp [hny]
            rw [show Eo.__eo_list_concat xf xa xb = Eo.Term.Stuck from
              nil_eq_req_not_list (Or.inr h) _]
            exact hinv2.rep_stuck
          | some yrh =>
            obtain ⟨ys, yr, hyl, hendy, hyrh, hny⟩ := hr2
            have hval := eo_list_concat_eoList xs ys hxf (by rw [← hxl]; exact hxa)
              (by rw [← hyl]; exact hxb) hendx hendy
            rw [← hxl, ← hyl] at hval
            have hxrh2 := Represents.grows hxrh hg2
            simp only [term_ne, Std.bind_ok]
            by_cases hq : yrh = nilh
            · have hxy : yr = xr := (Represents.eq_iff hinv2 hyrh hxrh2).mp hq
              subst hxy
              simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                Std.bind_ok]
              -- An operator that nests to the right: the elements of the first
              -- list, consed onto the second.
              have haf := Represents.grows ha (hg1.trans hg2)
              have hbf := Represents.grows hb (hg1.trans hg2)
              have hcf := Represents.grows hc (hg1.trans hg2)
              unfold generated.part0.Store.list_elements
              have hsz : (alloc.vec.Vec.new Term).val.length + b.val < s2.nodes.length + 1 := by
                have := hbf.lt
                simp only [alloc.vec.Vec.new, alloc.vec.Vec.length] at this ⊢; simp; omega
              step with list_elements_loop_spec s2 hinv2 h64 haf (alloc.vec.Vec.new Term) b true []
                xa (by simp [alloc.vec.Vec.new]) hbf hsz as ⟨r3, hr3⟩
              cases r3 with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
                exact ⟨hinv2, hg1.trans hg2⟩
              | Ok p =>
                obtain ⟨out, rest⟩ := p
                obtain ⟨zs, er, hzs, _, hxz, hendz, _, _⟩ := hr3
                simp only [List.nil_append] at hzs
                obtain ⟨rfl, _⟩ := eoList_inj2 hendx hendz xs zs (hxl.symm.trans hxz)
                simp only [Std.bind_ok]
                have hxr : xb ≠ Eo.Term.Stuck := hxb
                have hall : List.Forall₂ s2.Rep (alloc.vec.Vec.deref out).val xs := by
                  have : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
                  rw [this]; exact hzs
                have hnys : ∀ y ∈ xs, y ≠ Eo.Term.Stuck :=
                  eoList_valid_elems xs (hxl ▸ hva)
                unfold generated.part0.Store.list_build
                rw [is_left_assoc_false s2 haf hleft]
                simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
                have hlenE : (Slice.len (alloc.vec.Vec.deref out)).val = xs.length := by
                  have := hall.length_eq; simp [Slice.len] at this ⊢; omega
                apply WP.dspec_mono (list_build_loop_spec s2 h64 (alloc.vec.Vec.deref out) xs
                  hall hxf hnys hxr s2 c (Slice.len (alloc.vec.Vec.deref out)) hinv2
                  (Store.Grows.refl s2) haf (by omega)
                  (by rw [hlenE, List.drop_length]; exact hcf))
                rintro ⟨r4, s4⟩ ⟨hinv4, hg4, hr4⟩
                refine ⟨hinv4, (hg1.trans hg2).trans hg4, ?_⟩
                cases r4 with
                | Err e => trivial
                | Ok t =>
                  simp only at hr4 ⊢
                  rw [hval]; simp only [hnx, and_self, ↓reduceIte]; exact hr4
            · have hne : yr ≠ xr := fun h => hq ((Represents.eq_iff hinv2 hyrh hxrh2).mpr h)
              simp only [hq, decide_false, Bool.not_false, ite_true, Store.stuck_eq, Std.bind_ok,
                WP.dspec_ok, WP.uncurry'_pair]
              refine ⟨hinv2, hg1.trans hg2, ?_⟩
              rw [hval]; simp only [Ne.symm hne, and_false, ↓reduceIte]
              exact hinv2.rep_stuck

/-! ## `eo::list_len` -/

/-- logos's `list_len_rec` counts the elements of a list given by its end. -/
theorem list_len_rec_eoList {xf xr : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck) :
    ∀ ys, Eo.__eo_list_len_rec (eoList xf xr ys) = Eo.Term.Numeral ys.length := by
  intro ys
  induction ys with
  | nil =>
    simp only [eoList]
    unfold Eo.__eo_list_len_rec
    split <;> simp_all
  | cons y ys ih =>
    simp only [eoList]
    rw [Eo.__eo_list_len_rec.eq_def]
    simp [ih, Eo.__eo_add, SmtEval.native_zplus, Int.add_comm]

/-- `eo::list_len` on handles of an operator and a term: logos's
`__eo_list_len`. -/
theorem Store.builtin_spec_list_len (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b : Term} {xf xa : Eo.Term} (hargs : args.val = [a, b])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListLength args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_len xf xa)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListLength 2#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z, Eo.__eo_list_len y z = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_len_rec z) := fun _ _ => rfl
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_len Eo.Term.Stuck xa = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_len xf Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_len xf xa = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          num.Integer.from_usize_spec]
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hval : Eo.__eo_list_len xf xa = Eo.Term.Numeral ys.length := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend,
            list_len_rec_eoList (is_list_nil_not_apply hn) hxr ys]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        have hl : (alloc.vec.Vec.len tail).val = ys.length := by
          simp [alloc.vec.Vec.len]; exact hys.length_eq
        unfold Store.numeral
        rw [hval]
        apply WP.dspec_mono (Store.literal_numeral_spec s1 ((alloc.vec.Vec.len tail).val) hinv1 h64)
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        refine ⟨hinv2, hg1.trans hg2, ?_⟩
        cases r2 with
        | Err e => trivial
        | Ok t => simp only at hr2 ⊢; rw [← hl]; exact_mod_cast hr2

/-! ## `eo::list_rev` -/

/-- `reversed`: the vector with the first `i` elements of the slice after
it, last first. -/
theorem reversed_loop_spec (xs : Slice Term) :
    ∀ (out : alloc.vec.Vec Term) (i : Std.Usize), i.val ≤ xs.length →
      out.val.length + i.val < Usize.max →
      reversed_loop xs out i ⦃ r => r.val = out.val ++ (xs.val.take i.val).reverse ⦄div := by
  apply reversed_loop.fixpoint_induct xs
    (motive := fun loop => ∀ (out : alloc.vec.Vec Term) (i : Std.Usize), i.val ≤ xs.length →
      out.val.length + i.val < Usize.max →
      loop out i ⦃ r => r.val = out.val ++ (xs.val.take i.val).reverse ⦄div)
  · prove_adm
  · intro loop ih out i hi hcap
    simp only
    split
    · rename_i hpos
      step as ⟨i1, hi1⟩
      have hlt : i1.val < xs.val.length := by simp only [Slice.length] at hi; scalar_tac
      step as ⟨t, ht⟩
      have hcap1 : out.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec out t hcap1 as ⟨out1, hout1⟩
      apply WP.dspec_mono (ih out1 i1 (by scalar_tac) (by
        rw [hout1]; simp only [List.length_append, List.length_singleton]; scalar_tac))
      intro r hr
      have hi' : i.val = i1.val + 1 := by scalar_tac
      rw [hr, hout1, hi', ht, List.take_succ_eq_append_getElem hlt]
      simp only [List.reverse_append, List.reverse_singleton, List.append_assoc,
        List.singleton_append]
    · rename_i hz
      simp only [WP.dspec_ok]
      have : i.val = 0 := by scalar_tac
      simp [this]

/-- logos's walk to the nil stops at a nil. -/
theorem get_nil_rec_nil {xf xr : Eo.Term} (hn : Eo.__eo_is_list_nil xf xr = Eo.Term.Boolean true)
    (hxr : xr ≠ Eo.Term.Stuck) : Eo.__eo_get_nil_rec xf xr = xr := by
  have hna := is_list_nil_not_apply hn
  have hxf : xf ≠ Eo.Term.Stuck := by
    intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
  unfold Eo.__eo_get_nil_rec
  split <;> simp_all [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]

/-- logos's `list_rev_rec` puts the elements before the accumulator, last
first. -/
theorem rev_rec_eoList {xf xr : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck) :
    ∀ ys acc, acc ≠ Eo.Term.Stuck →
      Eo.__eo_list_rev_rec (eoList xf xr ys) acc = eoList xf acc ys.reverse := by
  intro ys
  induction ys with
  | nil =>
    intro acc hacc
    simp only [eoList, List.reverse_nil]
    unfold Eo.__eo_list_rev_rec
    split <;> simp_all
  | cons y ys ih =>
    intro acc hacc
    simp only [eoList]
    rw [Eo.__eo_list_rev_rec.eq_def]
    simp only []
    rw [ih _ (by simp), List.reverse_cons, eoList_append]
    rfl

/-- `eo::list_rev` on handles of an operator and a term: logos's
`__eo_list_rev`. -/
theorem Store.builtin_spec_list_rev (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b : Term} {xf xa : Eo.Term} (hargs : args.val = [a, b])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListRev args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_rev xf xa)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListRev 2#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z, Eo.__eo_list_rev y z = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_rev_rec z (Eo.__eo_get_nil_rec y z)) := fun _ _ => rfl
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_rev Eo.Term.Stuck xa = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_rev xf Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_rev xf xa = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have hva : TermValid xa := Store.Rep.valid' hinv hb
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hval : Eo.__eo_list_rev xf xa = eoList xf xr ys.reverse := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend,
            get_nil_rec_eoList hxf xr ys, get_nil_rec_nil hn hxr,
            rev_rec_eoList (is_list_nil_not_apply hn) hxr ys xr hxr]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        have hmax := hinv.table.hmax
        have h40 : (2 : Nat) ^ 40 ≤ Usize.max := h64
        have hnodes : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
        have htl : tail.val.length ≤ 2 ^ 32 := by
          simp only [alloc.vec.Vec.length] at hsz; omega
        unfold reversed
        step with reversed_loop_spec (alloc.vec.Vec.deref tail)
          (alloc.vec.Vec.with_capacity Term (Slice.len (alloc.vec.Vec.deref tail)))
          (Slice.len (alloc.vec.Vec.deref tail))
          (by simp [Slice.len, Slice.length])
          (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, Slice.len]; omega)
          as ⟨rv, hrv⟩
        have hrv' : rv.val = tail.val.reverse := by
          rw [hrv]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, Slice.len]
        have hall : List.Forall₂ s1.Rep (alloc.vec.Vec.deref rv).val ys.reverse := by
          have : (alloc.vec.Vec.deref rv).val = rv.val := by simp [alloc.vec.Vec.deref]
          rw [this, hrv']
          exact List.forall₂_reverse_iff.mpr hys
        have hny : ∀ y ∈ ys.reverse, y ≠ Eo.Term.Stuck := by
          intro y hy
          exact eoList_valid_elems ys (hxl ▸ hva) y (List.mem_reverse.mp hy)
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s1 (Represents.grows ha hg1) hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hlenE : (Slice.len (alloc.vec.Vec.deref rv)).val = ys.reverse.length := by
          have := hall.length_eq; simp [Slice.len] at this ⊢; omega
        apply WP.dspec_mono (list_build_loop_spec s1 h64 (alloc.vec.Vec.deref rv)
          ys.reverse hall hxf hny hxr s1 rest (Slice.len (alloc.vec.Vec.deref rv)) hinv1
          (Store.Grows.refl s1) (Represents.grows ha hg1) (by omega)
          (by rw [hlenE, List.drop_length]; exact hrest))
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        refine ⟨hinv2, hg1.trans hg2, ?_⟩
        cases r2 with
        | Err e => trivial
        | Ok t => simp only at hr2 ⊢; rw [hval]; exact hr2

/-! ## `eo::list_nth` -/

/-- A handle of a numeral holds that numeral's literal. -/
theorem Store.rep_numeral_lit {s : Store} {a : Term} {k : Int}
    (ha : s.Rep a (Eo.Term.Numeral k)) :
    s.nodes.val[a.val]! = TermData.Literal (lit.Lit.Numeral (num.Integer.ofInt k)) := by
  obtain ⟨hh, _⟩ := ha
  simp only [Embed.embedded_enc_Term, Embed.enc_Term] at hh
  cases hh with
  | lit _ _ _ hd => exact hd

/-- `object_index` on a handle of a term: the index if the term is a
numeral in `[0, 2^32)`, nothing otherwise. -/
theorem Store.object_index_rep {s : Store} {t : Term} {x : Eo.Term} (ha : s.Rep t x) :
    ∃ o, Store.object_index s t = ok (core.result.Result.Ok o) ∧
      match o with
      | some n => ∃ k : Int, x = Eo.Term.Numeral k ∧ (n.val : Int) = k
      | none => ∀ k : Int, x = Eo.Term.Numeral k → ¬ (0 ≤ k ∧ k < 2 ^ 32) := by
  have hnum : ∀ k, x = Eo.Term.Numeral k →
      s.nodes.val[t.val]! = TermData.Literal (lit.Lit.Numeral (num.Integer.ofInt k)) := by
    intro k hk; subst hk; exact Store.rep_numeral_lit ha
  unfold Store.object_index
  rw [Store.view_eq]
  simp only [ha.lt, ite_true, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases hd : s.nodes.val[t.val]! with
  | Literal l =>
    simp only
    rcases Store.rep_lit ha hd with ⟨b, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
        ⟨str, rfl, rfl⟩ | ⟨w, n, rfl, rfl, _⟩
    · exact ⟨none, rfl, fun k h => by cases h⟩
    · simp only [num.Integer.fits_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      by_cases hk : 0 ≤ i ∧ i < 2 ^ 32
      · obtain ⟨r, hr, hv⟩ := num.Integer.to_u32_spec (num.Integer.ofInt i)
        simp only [hk, hr, Std.bind_ok]
        refine ⟨some r, rfl, i, rfl, ?_⟩
        rw [hv, ite_eq_left (by rw [num.Integer.toInt_ofInt]; exact hk), num.Integer.toInt_ofInt]
      · simp only [hk, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨none, rfl, fun k h => by cases h; exact hk⟩
    · exact ⟨none, rfl, fun k h => by cases h⟩
    · exact ⟨none, rfl, fun k h => by cases h⟩
    · exact ⟨none, rfl, fun k h => by cases h⟩
  | _ =>
    simp only
    refine ⟨none, rfl, fun k h => ?_⟩
    have := hnum k h
    rw [hd] at this
    cases this

/-- logos's `list_nth_rec` at a numeral: the element at that place, or the
stuck term past the end or below zero. -/
theorem nth_rec_eoList_num {xf xr : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) :
    ∀ (ys : List Eo.Term) (k : Int),
      Eo.__eo_list_nth_rec (eoList xf xr ys) (Eo.Term.Numeral k) =
        if h : 0 ≤ k ∧ k.toNat < ys.length then ys[k.toNat] else Eo.Term.Stuck := by
  intro ys
  induction ys with
  | nil =>
    intro k
    simp only [eoList, List.length_nil, Nat.not_lt_zero, and_false, _root_.dite_false]
    unfold Eo.__eo_list_nth_rec
    split <;> simp_all
  | cons y ys ih =>
    intro k
    simp only [eoList]
    by_cases hk0 : k = 0
    · subst hk0; simp [Eo.__eo_list_nth_rec]
    · have hstep : Eo.__eo_list_nth_rec
            (Eo.Term.Apply (Eo.Term.Apply xf y) (eoList xf xr ys)) (Eo.Term.Numeral k) =
          Eo.__eo_list_nth_rec (eoList xf xr ys)
            (Eo.__eo_add (Eo.Term.Numeral k) (Eo.Term.Numeral (-1))) := by
        simp [Eo.__eo_list_nth_rec, hk0]
      have hadd : Eo.__eo_add (Eo.Term.Numeral k) (Eo.Term.Numeral (-1)) =
          Eo.Term.Numeral (k - 1) := by
        simp [Eo.__eo_add, SmtEval.native_zplus, Int.sub_eq_add_neg]
      rw [hstep, hadd, ih (k - 1)]
      by_cases hneg : k < 0
      · have h1 : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat < ys.length) := by omega
        have h2 : ¬ (0 ≤ k ∧ k.toNat < (y :: ys).length) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
      · have hpos : 0 < k := by omega
        have hidx : k.toNat = (k - 1).toNat + 1 := by omega
        by_cases hlt : (k - 1).toNat < ys.length
        · have h1 : 0 ≤ k - 1 ∧ (k - 1).toNat < ys.length := ⟨by omega, hlt⟩
          have h2 : 0 ≤ k ∧ k.toNat < (y :: ys).length := by
            simp only [List.length_cons]; omega
          rw [dite_eq_left h1, dite_eq_left h2]
          simp only [hidx, List.getElem_cons_succ]
        · have h1 : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat < ys.length) := by omega
          have h2 : ¬ (0 ≤ k ∧ k.toNat < (y :: ys).length) := by
            simp only [List.length_cons]; omega
          rw [dite_eq_right h1, dite_eq_right h2]

/-- logos's `list_nth_rec` at what is not a numeral (and not stuck): the
stuck term. -/
theorem nth_rec_eoList_nonnum {xf xr : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) :
    ∀ (ys : List Eo.Term) (xi : Eo.Term), xi ≠ Eo.Term.Stuck →
      (∀ k, xi ≠ Eo.Term.Numeral k) →
      Eo.__eo_list_nth_rec (eoList xf xr ys) xi = Eo.Term.Stuck := by
  intro ys
  induction ys with
  | nil =>
    intro xi hs hn
    simp only [eoList]
    unfold Eo.__eo_list_nth_rec
    split <;> simp_all
  | cons y ys _ =>
    intro xi hs hn
    simp only [eoList]
    have hadd : Eo.__eo_add xi (Eo.Term.Numeral (-1)) = Eo.Term.Stuck := by
      unfold Eo.__eo_add; split <;> simp_all
    rw [Eo.__eo_list_nth_rec.eq_def]
    split
    · simp_all
    · exact absurd rfl (hn 0)
    · rw [hadd]; unfold Eo.__eo_list_nth_rec; simp
    · simp_all

/-- `eo::list_nth` on handles of an operator, a term and an index: logos's
`__eo_list_nth`. -/
theorem Store.builtin_spec_list_nth (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xi : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xi) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListNth args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_nth xf xa xi)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListNth 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z w, Eo.__eo_list_nth y z w = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_nth_rec z w) := fun _ _ _ => rfl
  have hrecStuck : ∀ z, Eo.__eo_list_nth_rec z Eo.Term.Stuck = Eo.Term.Stuck := by
    intro z; cases z <;> simp [Eo.__eo_list_nth_rec]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_nth Eo.Term.Stuck xa xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_nth xf Eo.Term.Stuck xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxi : xi = Eo.Term.Stuck
    · subst hxi
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_nth xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef, hrecStuck, requires_ite]
        split_ifs <;> rfl
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxi, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_nth xf xa xi = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, h2]
        show generated.part0.Store.list_nth s1 (alloc.vec.Vec.deref tail) c ⦃ r s' => _ ⦄div
        have hval : Eo.__eo_list_nth xf xa xi = Eo.__eo_list_nth_rec (eoList xf xr ys) xi := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        have hna := is_list_nil_not_apply hn
        have hmax := hinv.table.hmax
        have hnodes : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
        have hly : ys.length ≤ 2 ^ 32 := by
          have := hys.length_eq; simp only [alloc.vec.Vec.length] at hsz; omega
        unfold generated.part0.Store.list_nth
        obtain ⟨o, ho, hoP⟩ := Store.object_index_rep (Represents.grows hc hg1)
        rw [ho]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        cases o with
        | none =>
          simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
          refine ⟨hinv1, hg1, ?_⟩
          have : Eo.__eo_list_nth_rec (eoList xf xr ys) xi = Eo.Term.Stuck := by
            by_cases hnum : ∃ k, xi = Eo.Term.Numeral k
            · obtain ⟨k, rfl⟩ := hnum
              have hk := hoP k rfl
              rw [nth_rec_eoList_num hna ys k, dite_eq_right]
              intro h; apply hk; refine ⟨h.1, ?_⟩; omega
            · exact nth_rec_eoList_nonnum hna ys xi hxi (fun k h => hnum ⟨k, h⟩)
          rw [hval, this]; exact hinv1.rep_stuck
        | some m =>
          obtain ⟨k, rfl, hmk⟩ := hoP
          have hk0 : 0 ≤ k := by omega
          have hnat : k.toNat = m.val := by omega
          simp only [lift, Std.bind_ok]
          have hi : ((UScalar.cast UScalarTy.Usize m : Std.Usize) : Nat) = (m.val : Nat) := by
            simp
          generalize hio : (UScalar.cast UScalarTy.Usize m : Std.Usize) = i at hi ⊢
          have hlenT := hys.length_eq
          split
          · rename_i hlt
            have hil : i.val < tail.val.length := by
              have : i.val < (Slice.len (alloc.vec.Vec.deref tail)).val := hlt
              simpa [Slice.len, alloc.vec.Vec.deref] using this
            have hlt' : m.val < ys.length := by omega
            have hidx : Slice.index_usize (alloc.vec.Vec.deref tail) i =
                ok (tail.val[m.val]'(by omega)) := by
              simp [Slice.index_usize, alloc.vec.Vec.deref, hi,
                List.getElem?_eq_getElem (show m.val < tail.val.length by omega)]
            simp only [hidx, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv1, hg1, ?_⟩
            have : Eo.__eo_list_nth_rec (eoList xf xr ys) (Eo.Term.Numeral k) =
                ys[m.val]'hlt' := by
              rw [nth_rec_eoList_num hna ys k, dite_eq_left ⟨hk0, by omega⟩]
              simp only [hnat]
            rw [hval, this]
            exact hys.get _ _
          · rename_i hge
            simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
            refine ⟨hinv1, hg1, ?_⟩
            have hge' : ¬ m.val < ys.length := by
              intro hlt
              apply hge
              show i.val < (Slice.len (alloc.vec.Vec.deref tail)).val
              simp [Slice.len, alloc.vec.Vec.deref]; omega
            have : Eo.__eo_list_nth_rec (eoList xf xr ys) (Eo.Term.Numeral k) = Eo.Term.Stuck := by
              rw [nth_rec_eoList_num hna ys k, dite_eq_right]
              intro h; exact hge' (by omega)
            rw [hval, this]; exact hinv1.rep_stuck

/-! ## `eo::list_find` -/

/-- `position_loop`: the first place below `i` where the slice has `x`, or
`found` if there is none. -/
theorem position_loop_spec (xs : Slice Term) (x : Term) :
    ∀ (found : Option Std.Usize) (i : Std.Usize), i.val ≤ xs.length →
      position_loop xs x found i ⦃ r =>
        (r.map (·.val)) = ((xs.val.take i.val).findIdx? (fun t => decide (t = x))).or (found.map (·.val)) ⦄div := by
  apply position_loop.fixpoint_induct xs x
    (motive := fun loop => ∀ (found : Option Std.Usize) (i : Std.Usize), i.val ≤ xs.length →
      loop found i ⦃ r =>
        (r.map (·.val)) = ((xs.val.take i.val).findIdx? (fun t => decide (t = x))).or (found.map (·.val)) ⦄div)
  · prove_adm
  · intro loop ih found i hi
    simp only
    split
    · rename_i hpos
      step as ⟨i1, hi1⟩
      have hlt : i1.val < xs.val.length := by simp only [Slice.length] at hi; scalar_tac
      step as ⟨t, ht⟩
      have hi' : i.val = i1.val + 1 := by scalar_tac
      -- the take of i is the take of i1 and the element at i1
      have htake : xs.val.take i.val = xs.val.take i1.val ++ [xs.val[i1.val]] := by
        rw [hi', List.take_succ_eq_append_getElem hlt]
      have hlen1 : (xs.val.take i1.val).length = i1.val := by
        simp only [List.length_take]; omega
      simp only [Term.Insts.CoreCmpPartialEqTerm.eq, Std.bind_ok]
      subst ht
      have hle1 : i1.val ≤ xs.length := by simp only [Slice.length] at hi ⊢; omega
      by_cases htx : (xs.val)[i1.val] = x
      · simp only [htx, decide_true, ite_true]
        apply WP.dspec_mono (ih (some i1) i1 hle1)
        intro r hr
        rw [hr, htake, List.findIdx?_append, hlen1]
        simp [htx]
      · simp only [htx, decide_false, Bool.false_eq_true, ite_false]
        apply WP.dspec_mono (ih found i1 hle1)
        intro r hr
        rw [hr, htake, List.findIdx?_append]
        simp [htx]
    · rename_i hz
      simp only [WP.dspec_ok]
      have : i.val = 0 := by scalar_tac
      simp [this]

/-- logos's `list_find_rec` from a numeral `k`: `k` plus the first place of
`z`, or -1. -/
theorem find_rec_eoList {xf xr z : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck)
    (hz : z ≠ Eo.Term.Stuck) :
    ∀ (ys : List Eo.Term), (∀ y ∈ ys, y ≠ Eo.Term.Stuck) → ∀ k : Int,
      Eo.__eo_list_find_rec (eoList xf xr ys) z (Eo.Term.Numeral k) =
        match ys.findIdx? (fun y => decide (y = z)) with
        | some j => Eo.Term.Numeral (k + j)
        | none => Eo.Term.Numeral (-1) := by
  intro ys
  induction ys with
  | nil =>
    intro _ k
    simp only [eoList, List.findIdx?_nil]
    unfold Eo.__eo_list_find_rec
    split <;> simp_all
  | cons y ys ih =>
    intro hny k
    simp only [eoList]
    have hy : y ≠ Eo.Term.Stuck := hny y (by simp)
    have heq : Eo.__eo_eq y z = Eo.Term.Boolean (decide (y = z)) := by
      unfold Eo.__eo_eq; split <;> simp_all [Eo.native_teq, eq_comm]
    have hadd : Eo.__eo_add (Eo.Term.Numeral k) (Eo.Term.Numeral 1) =
        Eo.Term.Numeral (k + 1) := by
      simp [Eo.__eo_add, SmtEval.native_zplus]
    have hstep : Eo.__eo_list_find_rec (Eo.Term.Apply (Eo.Term.Apply xf y) (eoList xf xr ys)) z
          (Eo.Term.Numeral k) =
        Eo.__eo_ite (Eo.__eo_eq y z) (Eo.Term.Numeral k)
          (Eo.__eo_list_find_rec (eoList xf xr ys) z
            (Eo.__eo_add (Eo.Term.Numeral k) (Eo.Term.Numeral 1))) := by
      rw [Eo.__eo_list_find_rec.eq_def]; simp
    rw [hstep, heq, hadd, List.findIdx?_cons]
    by_cases hyz : y = z
    · simp [hyz, Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq]
    · rw [ih (fun w hw => hny w (by simp [hw])) (k + 1)]
      simp only [hyz, decide_false, Bool.false_eq_true, ite_false]
      simp only [Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq]
      cases List.findIdx? (fun y => decide (y = z)) ys with
      | none => simp
      | some j =>
        have hkj : k + 1 + (j : Int) = k + ((j + 1 : Nat) : Int) := by push_cast; omega
        simp [hkj]


/-- Searching the handles of a list for a handle is searching its terms for
the term the handle stands for. -/
theorem findIdx_rep {s : Store} (hinv : s.Inv) {c : Term} {xi : Eo.Term} (hc : s.Rep c xi) :
    ∀ {ts : List Term} {ys : List Eo.Term}, List.Forall₂ s.Rep ts ys →
      ts.findIdx? (fun t => decide (t = c)) = ys.findIdx? (fun y => decide (y = xi))
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    rw [List.findIdx?_cons, List.findIdx?_cons, findIdx_rep hinv hc hs]
    simp [Store.Rep.eq_iff hinv h hc]

/-- `eo::list_find` on handles of an operator, a list and a term: logos's
`__eo_list_find`. -/
theorem Store.builtin_spec_list_find (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xi : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xi) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListFind args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_find xf xa xi)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListFind 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z w, Eo.__eo_list_find y z w = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_find_rec z w (Eo.Term.Numeral 0)) := fun _ _ _ => rfl
  have hrecStuck : ∀ z, Eo.__eo_list_find_rec z Eo.Term.Stuck (Eo.Term.Numeral 0) =
      Eo.Term.Stuck := by
    intro z; cases z <;> simp [Eo.__eo_list_find_rec]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_find Eo.Term.Stuck xa xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_find xf Eo.Term.Stuck xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxi : xi = Eo.Term.Stuck
    · subst hxi
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_find xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef, hrecStuck, requires_ite]
        split_ifs <;> rfl
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxi, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_find xf xa xi = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, h2]
        have hva : TermValid xa := Store.Rep.valid' hinv hb
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hxl ▸ hva)
        have hval : Eo.__eo_list_find xf xa xi =
            Eo.__eo_list_find_rec (eoList xf xr ys) xi (Eo.Term.Numeral 0) := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        rw [find_rec_eoList (is_list_nil_not_apply hn) hxr hxi ys hny 0] at hval
        have hidx := findIdx_rep hinv1 (Represents.grows hc hg1) hys
        unfold position
        step with position_loop_spec (alloc.vec.Vec.deref tail) c none
          (Slice.len (alloc.vec.Vec.deref tail)) (by simp [Slice.len, Slice.length])
          as ⟨o, ho⟩
        have ho' : o.map (·.val) = ys.findIdx? (fun y => decide (y = xi)) := by
          rw [ho, ← hidx]; simp [Slice.len, alloc.vec.Vec.deref]
        cases o with
        | none =>
          simp only [num.Integer.one_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt,
            Std.bind_ok]
          have hnone : ys.findIdx? (fun y => decide (y = xi)) = none := by
            rw [← ho']; rfl
          rw [hnone] at hval
          unfold Store.numeral
          apply WP.dspec_mono (Store.literal_numeral_spec s1 (-1) hinv1 h64)
          rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
          refine ⟨hinv2, hg1.trans hg2, ?_⟩
          cases r2 with
          | Err e => trivial
          | Ok t => simp only at hr2 ⊢; rw [hval]; exact hr2
        | some i =>
          simp only [num.Integer.from_usize_spec, Std.bind_ok]
          have hsome : ys.findIdx? (fun y => decide (y = xi)) = some i.val := by
            rw [← ho']; rfl
          rw [hsome] at hval
          unfold Store.numeral
          apply WP.dspec_mono (Store.literal_numeral_spec s1 (i.val : Int) hinv1 h64)
          rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
          refine ⟨hinv2, hg1.trans hg2, ?_⟩
          cases r2 with
          | Err e => trivial
          | Ok t => simp only at hr2 ⊢; rw [hval]; simpa using hr2


/-! ## `eo::list_erase` -/

/-- `without_first_loop`: what is already out, then the rest of the slice
from `i`, without its first `x` unless one was erased already. -/
theorem without_first_loop_spec (xs : Slice Term) (x : Term) :
    ∀ (out : alloc.vec.Vec Term) (erased : Bool) (i : Std.Usize), i.val ≤ xs.length →
      out.val.length + (xs.length - i.val) < Usize.max →
      without_first_loop xs x out erased i ⦃ r =>
        r.val = out.val ++ (if erased then xs.val.drop i.val
          else (xs.val.drop i.val).eraseP (fun t => decide (t = x))) ⦄div := by
  apply without_first_loop.fixpoint_induct xs x
    (motive := fun loop => ∀ (out : alloc.vec.Vec Term) (erased : Bool) (i : Std.Usize),
      i.val ≤ xs.length → out.val.length + (xs.length - i.val) < Usize.max →
      loop out erased i ⦃ r =>
        r.val = out.val ++ (if erased then xs.val.drop i.val
          else (xs.val.drop i.val).eraseP (fun t => decide (t = x))) ⦄div)
  · prove_adm
  · intro loop ih out erased i hi hcap
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < xs.val.length := by simp [Slice.len] at hlt ⊢; scalar_tac
      have hdrop : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hlt'
      have hle : i.val + 1 ≤ xs.length := by simp only [Slice.length] at hi ⊢; omega
      cases erased with
      | true =>
        simp only [ite_true]
        step as ⟨t, ht⟩
        have hcap1 : out.val.length < Usize.max := by simp only [Slice.length] at hcap; omega
        step with alloc.vec.Vec.push_spec out t hcap1 as ⟨out1, hout1⟩
        step as ⟨i2, hi2⟩
        apply WP.dspec_mono (ih out1 true i2 (by scalar_tac) (by
          rw [hout1]; simp only [List.length_append, List.length_singleton, Slice.length] at hcap ⊢
          scalar_tac))
        intro r hr
        rw [hr, hout1, hdrop, hi2, ht]
        simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step as ⟨t, ht⟩
        simp only [Term.Insts.CoreCmpPartialEqTerm.eq, Std.bind_ok]
        subst ht
        by_cases htx : xs.val[i.val] = x
        · simp only [htx, decide_true, ite_true, Std.bind_ok]
          step as ⟨i2, hi2⟩
          apply WP.dspec_mono (ih out true i2 (by scalar_tac) (by
            simp only [Slice.length] at hcap ⊢; scalar_tac))
          intro r hr
          rw [hr, hdrop, hi2]
          simp [htx]
        · simp only [htx, decide_false, Bool.false_eq_true, ite_false]
          have hcap1 : out.val.length < Usize.max := by simp only [Slice.length] at hcap; omega
          step with alloc.vec.Vec.push_spec out _ hcap1 as ⟨out1, hout1⟩
          step as ⟨i2, hi2⟩
          apply WP.dspec_mono (ih out1 false i2 (by scalar_tac) (by
            rw [hout1]; simp only [List.length_append, List.length_singleton, Slice.length] at hcap ⊢
            scalar_tac))
          intro r hr
          rw [hr, hout1, hi2, hdrop,
            List.eraseP_cons_of_neg (p := fun t => decide (t = x)) (by simpa using htx)]
          simp
    · rename_i hge
      simp only [WP.dspec_ok]
      have : xs.val.length ≤ i.val := by simp [Slice.len] at hge ⊢; scalar_tac
      simp [List.drop_eq_nil_of_le this]

/-- logos's `list_erase_rec`: the list without the first place of `z`, ending
in the same nil. -/
theorem erase_rec_eoList {xf xr z : Eo.Term}
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck)
    (hz : z ≠ Eo.Term.Stuck) :
    ∀ (ys : List Eo.Term), (∀ y ∈ ys, y ≠ Eo.Term.Stuck) →
      Eo.__eo_list_erase_rec (eoList xf xr ys) z =
        eoList xf xr (ys.eraseP (fun y => decide (y = z))) := by
  intro ys
  induction ys with
  | nil =>
    intro _
    simp only [eoList, List.eraseP_nil]
    unfold Eo.__eo_list_erase_rec
    split <;> simp_all
  | cons y ys ih =>
    intro hny
    have hy : y ≠ Eo.Term.Stuck := hny y (by simp)
    have heq : Eo.__eo_eq y z = Eo.Term.Boolean (decide (y = z)) := by
      unfold Eo.__eo_eq; split <;> simp_all [Eo.native_teq, eq_comm]
    have hstep : Eo.__eo_list_erase_rec (Eo.Term.Apply (Eo.Term.Apply xf y) (eoList xf xr ys)) z =
        Eo.__eo_ite (Eo.__eo_eq y z) (eoList xf xr ys)
          (Eo.__eo_mk_apply (Eo.Term.Apply xf y) (Eo.__eo_list_erase_rec (eoList xf xr ys) z)) := by
      rw [Eo.__eo_list_erase_rec.eq_def]; simp
    simp only [eoList]
    rw [hstep, heq, ih (fun w hw => hny w (by simp [hw]))]
    by_cases hyz : y = z
    · simp [hyz, Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq]
    · have hne := eoList_ne_stuck (xf := xf) hxr (ys.eraseP (fun y => decide (y = z)))
      simp [hyz, Eo.__eo_ite, SmtEval.native_ite, Eo.native_teq, List.eraseP_cons_of_neg,
        Eo.__eo_mk_apply, eoList]

/-- Erasing a handle from a list of handles is erasing the term it stands for
from their terms. -/
theorem eraseP_rep {s : Store} (hinv : s.Inv) {c : Term} {xi : Eo.Term} (hc : s.Rep c xi) :
    ∀ {ts : List Term} {ys : List Eo.Term}, List.Forall₂ s.Rep ts ys →
      List.Forall₂ s.Rep (ts.eraseP (fun t => decide (t = c)))
        (ys.eraseP (fun y => decide (y = xi)))
  | _, _, .nil => by simp
  | _, _, .cons (a := t) (b := y) h hs => by
    by_cases hty : y = xi
    · have htc : t = c := (Store.Rep.eq_iff hinv h hc).mpr hty
      simp [htc, hty, hs]
    · have htc : ¬ t = c := fun e => hty ((Store.Rep.eq_iff hinv h hc).mp e)
      rw [List.eraseP_cons_of_neg (p := fun t => decide (t = c)) (by simpa using htc),
        List.eraseP_cons_of_neg (p := fun y => decide (y = xi)) (by simpa using hty)]
      exact List.Forall₂.cons h (eraseP_rep hinv hc hs)

/-- `eo::list_erase` on handles of an operator, a list and a term: logos's
`__eo_list_erase`. -/
theorem Store.builtin_spec_list_erase (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xi : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xi) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListErase args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_erase xf xa xi)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListErase 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z w, Eo.__eo_list_erase y z w = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_erase_rec z w) := fun _ _ _ => rfl
  have hrecStuck : ∀ z, Eo.__eo_list_erase_rec z Eo.Term.Stuck = Eo.Term.Stuck := by
    intro z; cases z <;> simp [Eo.__eo_list_erase_rec]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_erase Eo.Term.Stuck xa xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_erase xf Eo.Term.Stuck xi = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxi : xi = Eo.Term.Stuck
    · subst hxi
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_erase xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef, hrecStuck, requires_ite]
        split_ifs <;> rfl
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxi, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_erase xf xa xi = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, h2]
        have hva : TermValid xa := Store.Rep.valid' hinv hb
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hxl ▸ hva)
        have hval : Eo.__eo_list_erase xf xa xi = eoList xf xr (ys.eraseP (fun y => decide (y = xi))) := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend,
            erase_rec_eoList (is_list_nil_not_apply hn) hxr hxi ys hny]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        have hmax := hinv.table.hmax
        have h40 : (2 : Nat) ^ 40 ≤ Usize.max := h64
        have hnodes : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
        have htl : tail.val.length ≤ 2 ^ 32 := by
          simp only [alloc.vec.Vec.length] at hsz; omega
        unfold without_first
        step with without_first_loop_spec (alloc.vec.Vec.deref tail) c
          (alloc.vec.Vec.with_capacity Term (Slice.len (alloc.vec.Vec.deref tail))) false 0#usize
          (by simp)
          (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, Slice.length]; omega)
          as ⟨rv, hrv⟩
        have hrv' : rv.val = tail.val.eraseP (fun t => decide (t = c)) := by
          rw [hrv]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]
        have hall : List.Forall₂ s1.Rep (alloc.vec.Vec.deref rv).val (ys.eraseP (fun y => decide (y = xi))) := by
          have : (alloc.vec.Vec.deref rv).val = rv.val := by simp [alloc.vec.Vec.deref]
          rw [this, hrv']
          exact eraseP_rep hinv1 (Represents.grows hc hg1) hys
        have hny' : ∀ y ∈ (ys.eraseP (fun y => decide (y = xi))), y ≠ Eo.Term.Stuck :=
          fun y hy => hny y (List.mem_of_mem_eraseP hy)
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s1 (Represents.grows ha hg1) hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hlenE : (Slice.len (alloc.vec.Vec.deref rv)).val = (ys.eraseP (fun y => decide (y = xi))).length := by
          have := hall.length_eq; simp [Slice.len] at this ⊢; omega
        apply WP.dspec_mono (list_build_loop_spec s1 h64 (alloc.vec.Vec.deref rv)
          (ys.eraseP (fun y => decide (y = xi))) hall hxf hny' hxr s1 rest (Slice.len (alloc.vec.Vec.deref rv)) hinv1
          (Store.Grows.refl s1) (Represents.grows ha hg1) (by omega)
          (by rw [hlenE, List.drop_length]; exact hrest))
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        refine ⟨hinv2, hg1.trans hg2, ?_⟩
        cases r2 with
        | Err e => trivial
        | Ok t => simp only at hr2 ⊢; rw [hval]; exact hr2


/-! ## `eo::list_setof` -/

/-- A handle is among handles exactly when the term it stands for is among
theirs. -/
theorem rep_mem_iff {s : Store} (hinv : s.Inv) {t : Term} {y : Eo.Term} (ht : s.Rep t y) :
    ∀ {ts : List Term} {ys : List Eo.Term}, List.Forall₂ s.Rep ts ys → (t ∈ ts ↔ y ∈ ys)
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    simp only [List.mem_cons]
    rw [Store.Rep.eq_iff hinv ht h, rep_mem_iff hinv ht hs]

theorem foldl_firstOccStep_rep {s : Store} (hinv : s.Inv) :
    ∀ {ts : List Term} {ys : List Eo.Term}, List.Forall₂ s.Rep ts ys →
      ∀ {at_ : List Term} {ay : List Eo.Term}, List.Forall₂ s.Rep at_ ay →
      List.Forall₂ s.Rep (ts.foldl firstOccStep at_) (ys.foldl firstOccStep ay)
  | _, _, .nil, _, _, hacc => hacc
  | _, _, .cons (a := t) (b := y) h hs, at_, ay, hacc => by
    simp only [List.foldl_cons]
    apply foldl_firstOccStep_rep hinv hs
    unfold firstOccStep
    by_cases hy : y ∈ ay
    · have ht : t ∈ at_ := (rep_mem_iff hinv h hacc).mpr hy
      simp [ht, hy, hacc]
    · have ht : t ∉ at_ := fun e => hy ((rep_mem_iff hinv h hacc).mp e)
      simp only [ht, hy, ite_false]
      exact List.rel_append hacc (List.Forall₂.cons h List.Forall₂.nil)

theorem firstOcc_rep {s : Store} (hinv : s.Inv) {ts : List Term} {ys : List Eo.Term}
    (h : List.Forall₂ s.Rep ts ys) : List.Forall₂ s.Rep (firstOcc ts) (firstOcc ys) :=
  foldl_firstOccStep_rep hinv h List.Forall₂.nil

theorem setofL_mem {α : Type} [DecidableEq α] {y : α} :
    ∀ {l : List α}, y ∈ setofL l → y ∈ l
  | [], h => by simp [setofL] at h
  | x :: l, h => by
    simp only [setofL, List.mem_cons, List.mem_filter] at h
    rcases h with h | ⟨h, -⟩
    · simp [h]
    · exact List.mem_cons_of_mem _ (setofL_mem h)

theorem setofL_sublist {α : Type} [DecidableEq α] : ∀ (l : List α), (setofL l).Sublist l
  | [] => by simp [setofL]
  | x :: l => by
    simp only [setofL]
    exact ((List.filter_sublist).trans (setofL_sublist l)).cons_cons x

/-- A list whose set is as long as it has no element twice: its set is
itself (the runtime's `eo::list_setof` then returns its argument). -/
theorem setofL_eq_of_length {α : Type} [DecidableEq α] {l : List α}
    (h : (setofL l).length = l.length) : setofL l = l :=
  (setofL_sublist l).eq_of_length h

/-- logos's `list_erase_all_rec`: the list without `z`, ending in the same
nil. -/
theorem erase_all_rec_eoList {xf xr z : Eo.Term} (hxf : xf ≠ Eo.Term.Stuck)
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck)
    (hz : z ≠ Eo.Term.Stuck) :
    ∀ (ys : List Eo.Term), (∀ y ∈ ys, y ≠ Eo.Term.Stuck) →
      Eo.__eo_list_erase_all_rec (eoList xf xr ys) z =
        eoList xf xr (ys.filter (fun y => decide (y ≠ z))) := by
  intro ys
  induction ys with
  | nil =>
    intro _
    simp only [eoList, List.filter_nil]
    unfold Eo.__eo_list_erase_all_rec
    split <;> simp_all
  | cons y ys ih =>
    intro hny
    have hy : y ≠ Eo.Term.Stuck := hny y (by simp)
    have heq : Eo.__eo_eq z y = Eo.Term.Boolean (decide (y = z)) := by
      unfold Eo.__eo_eq; split <;> simp_all [Eo.native_teq]
    have hrest := ih (fun w hw => hny w (by simp [hw]))
    have hne : ∀ l, eoList xf xr l ≠ Eo.Term.Stuck := eoList_ne_stuck hxr
    simp only [eoList]
    rw [Eo.__eo_list_erase_all_rec.eq_def]
    simp only [hrest, heq]
    by_cases hyz : y = z
    · simp [hyz, Eo.__eo_not, SmtEval.native_not, Eo.__eo_prepend_if, hne]
    · simp [hyz, Eo.__eo_not, SmtEval.native_not, Eo.__eo_prepend_if, hne, eoList]

/-- logos's `list_setof_rec`: `setofL` of the elements, ending in the same
nil. -/
theorem setof_rec_eoList {xf xr : Eo.Term} (hxf : xf ≠ Eo.Term.Stuck)
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck) :
    ∀ (ys : List Eo.Term), (∀ y ∈ ys, y ≠ Eo.Term.Stuck) →
      Eo.__eo_list_setof_rec (eoList xf xr ys) = eoList xf xr (setofL ys) := by
  intro ys
  induction ys with
  | nil =>
    intro _
    simp only [eoList, setofL]
    unfold Eo.__eo_list_setof_rec
    split <;> simp_all
  | cons y ys ih =>
    intro hny
    have hy : y ≠ Eo.Term.Stuck := hny y (by simp)
    have hys : ∀ w ∈ ys, w ≠ Eo.Term.Stuck := fun w hw => hny w (by simp [hw])
    have hset : ∀ w ∈ setofL ys, w ≠ Eo.Term.Stuck := fun w hw => hys w (setofL_mem hw)
    have hne : ∀ l, eoList xf xr l ≠ Eo.Term.Stuck := eoList_ne_stuck hxr
    simp only [eoList, setofL]
    rw [Eo.__eo_list_setof_rec.eq_def]
    simp only [ih hys, erase_all_rec_eoList hxf hna hxr hy (setofL ys) hset]
    simp [Eo.__eo_mk_apply, hne]

/-- `eo::list_setof` on handles of an operator and a list: logos's
`__eo_list_setof`. -/
theorem Store.builtin_spec_list_setof (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b : Term} {xf xa : Eo.Term} (hargs : args.val = [a, b])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hinv : s.Inv) (h64 : Platform64)
    (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListSetof args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_setof xf xa)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListSetof 2#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hdef : ∀ y z, Eo.__eo_list_setof y z = Eo.__eo_requires (Eo.__eo_is_list y z)
      (Eo.Term.Boolean true) (Eo.__eo_list_setof_rec z) := fun _ _ => rfl
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_two hargs ha hb as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_setof Eo.Term.Stuck xa = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_setof xf Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hdef]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    simp only [h0, Std.bind_ok]
    unfold generated.part0.Store.list_of_one
    simp only [h1, Std.bind_ok]
    step with list_parts_spec n hnil s hinv h64 hrem ha hb hleft as ⟨r, s1, hinv1, hg1, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv1, hg1⟩
    | Ok o =>
      cases o with
      | none =>
        obtain ⟨ys, xr, hxl, hend, hn⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv1, hg1, ?_⟩
        have : Eo.__eo_list_setof xf xa = Eo.Term.Stuck := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
        rw [this]; exact hinv1.rep_stuck
      | some p =>
        obtain ⟨tail, rest⟩ := p
        obtain ⟨ys, xr, hys, hrest, hxl, hend, hn, hsz⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have hva : TermValid xa := Store.Rep.valid' hinv hb
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hxl ▸ hva)
        have hval : Eo.__eo_list_setof xf xa = eoList xf xr (setofL ys) := by
          rw [hdef, hxl, is_list_eoList ys hxf (by rw [← hxl]; exact hxa) hend,
            setof_rec_eoList hxf (is_list_nil_not_apply hn) hxr ys hny]
          simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
        have hmax := hinv.table.hmax
        have h40 : (2 : Nat) ^ 40 ≤ Usize.max := h64
        have hnodes : s.nodes.val.length ≤ 2 ^ 32 := by scalar_tac
        have htl : tail.val.length ≤ 2 ^ 32 := by
          simp only [alloc.vec.Vec.length] at hsz; omega
        have hlt32 : (alloc.vec.Vec.deref tail).length < 2 ^ 32 := by
          have h1 : tail.val.length ≤ s.nodes.length := by
            simpa [alloc.vec.Vec.length] using hsz
          have h2 : s.nodes.length ≤ U32.max := hmax
          have h3 : (alloc.vec.Vec.deref tail).length = tail.val.length := by
            simp [alloc.vec.Vec.deref, Slice.length]
          rw [h3]; scalar_tac
        step with first_occurrences_spec (alloc.vec.Vec.deref tail) hlt32 h64 as ⟨rv, hrv⟩
        have hall : List.Forall₂ s1.Rep (alloc.vec.Vec.deref rv).val (setofL ys) := by
          have : (alloc.vec.Vec.deref rv).val = rv.val := by simp [alloc.vec.Vec.deref]
          rw [this, hrv, ← firstOcc_eq_setofL]
          exact firstOcc_rep hinv1 (by simpa [alloc.vec.Vec.deref] using hys)
        have hny' : ∀ y ∈ setofL ys, y ≠ Eo.Term.Stuck :=
          fun y hy => hny y (setofL_mem hy)
        by_cases hkeep : alloc.vec.Vec.len rv = alloc.vec.Vec.len tail
        · -- Nothing repeats: the argument itself, which already stands for
          -- the list of `ys`, its own set.
          simp only [hkeep, ite_true, WP.dspec_ok, WP.uncurry'_pair]
          refine ⟨hinv1, hg1, ?_⟩
          have hl : (setofL ys).length = ys.length := by
            have h1 : rv.val.length = (setofL ys).length := by
              have e : (alloc.vec.Vec.deref rv).val = rv.val := by simp [alloc.vec.Vec.deref]
              rw [← e]; exact hall.length_eq
            have h2 := (show List.Forall₂ s1.Rep tail.val ys by
              simpa [alloc.vec.Vec.deref] using hys).length_eq
            have h3 : rv.val.length = tail.val.length := by
              have := congrArg UScalar.val hkeep
              simpa [alloc.vec.Vec.len] using this
            omega
          rw [hval, setofL_eq_of_length hl, ← hxl]
          exact Store.Rep.grows hb hg1
        simp only [hkeep, ite_false]
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s1 (Represents.grows ha hg1) hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hlenE : (Slice.len (alloc.vec.Vec.deref rv)).val = (setofL ys).length := by
          have := hall.length_eq; simp [Slice.len] at this ⊢; omega
        apply WP.dspec_mono (list_build_loop_spec s1 h64 (alloc.vec.Vec.deref rv)
          (setofL ys) hall hxf hny' hxr s1 rest (Slice.len (alloc.vec.Vec.deref rv)) hinv1
          (Store.Grows.refl s1) (Represents.grows ha hg1) (by omega)
          (by rw [hlenE, List.drop_length]; exact hrest))
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        refine ⟨hinv2, hg1.trans hg2, ?_⟩
        cases r2 with
        | Err e => trivial
        | Ok t => simp only at hr2 ⊢; rw [hval]; exact hr2


/-! ## `eo::list_diff` and `eo::list_inter` -/

/-- `selectL` on terms: what logos's `list_diff_rec` (`false`) and
`list_inter_rec` (`true`) keep. -/
def selectE (paired : Bool) : List Eo.Term → List Eo.Term → List Eo.Term
  | [], _ => []
  | x :: xs, R => (if decide (x ∈ R) = paired then [x] else []) ++ selectE paired xs (R.erase x)

/-- A list of `f` ending in a nil that is no application of `f`: its
elements are determined. -/
theorem eoList_inj {xf xr : Eo.Term} (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) :
    ∀ l1 l2 : List Eo.Term, eoList xf xr l1 = eoList xf xr l2 → l1 = l2
  | [], [] => fun _ => rfl
  | [], y :: l2 => fun h => absurd h (hna _ _ _)
  | x :: l1, [] => fun h => absurd h.symm (hna _ _ _)
  | x :: l1, y :: l2 => fun h => by
    simp only [eoList, Eo.Term.Apply.injEq] at h
    rw [h.1.2, eoList_inj hna l1 l2 h.2]

theorem erase_eq_eraseP_term (l : List Eo.Term) (x : Eo.Term) :
    l.erase x = l.eraseP (fun y => decide (y = x)) := by
  rw [List.erase_eq_eraseP]; congr 1; funext y
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm

theorem eraseP_eq_self_iff {l : List Eo.Term} {x : Eo.Term} :
    l.eraseP (fun y => decide (y = x)) = l ↔ x ∉ l := by
  constructor
  · intro h hx
    have := List.length_eraseP_of_mem (p := fun y => decide (y = x)) hx (decide_eq_true rfl)
    rw [h] at this
    have : 0 < l.length := List.length_pos_of_mem hx
    omega
  · intro hx
    exact List.eraseP_of_forall_not (fun y hy e => hx (by simp at e; exact e ▸ hy))

theorem erase_rep_term (l : List Term) (c : Term) :
    l.erase c = l.eraseP (fun t => decide (t = c)) := by
  rw [List.erase_eq_eraseP]; congr 1; funext y
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm

/-- Erasing a handle from handles is erasing its term from their terms. -/
theorem erase_rep {s : Store} (hinv : s.Inv) {c : Term} {xi : Eo.Term} (hc : s.Rep c xi)
    {ts : List Term} {ys : List Eo.Term} (h : List.Forall₂ s.Rep ts ys) :
    List.Forall₂ s.Rep (ts.erase c) (ys.erase xi) := by
  rw [erase_rep_term, erase_eq_eraseP_term]; exact eraseP_rep hinv hc h

/-- `multiset_select` over handles is `selectE` over their terms. -/
theorem selectL_rep {s : Store} (hinv : s.Inv) (paired : Bool) :
    ∀ {xs : List Term} {xs' : List Eo.Term}, List.Forall₂ s.Rep xs xs' →
      ∀ {ys : List Term} {ys' : List Eo.Term}, List.Forall₂ s.Rep ys ys' →
      List.Forall₂ s.Rep (selectL paired xs ys) (selectE paired xs' ys')
  | _, _, .nil, _, _, _ => by simp [selectL, selectE]
  | _, _, .cons (a := x) (b := x') h hs, ys, ys', hys => by
    simp only [selectL, selectE]
    have hmem : (x ∈ ys) ↔ (x' ∈ ys') := rep_mem_iff hinv h hys
    apply List.rel_append
    · by_cases hx : x' ∈ ys'
      · have : x ∈ ys := hmem.mpr hx
        by_cases hp : paired <;> simp [this, hx, hp, h]
      · have : x ∉ ys := fun e => hx (hmem.mp e)
        by_cases hp : paired <;> simp [this, hx, hp, h]
    · exact selectL_rep hinv paired hs (erase_rep hinv h hys)

/-- logos's `list_diff_rec` (`inter` is false) and `list_inter_rec`
(`inter` is true): `selectE` of the elements, ending in the first list's
nil. -/
theorem diff_inter_rec_eoList (inter : Bool) {xf xr xr' : Eo.Term} (hxf : xf ≠ Eo.Term.Stuck)
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck)
    (hna' : ∀ g a c, xr' ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr' : xr' ≠ Eo.Term.Stuck) :
    ∀ (ys zs : List Eo.Term), (∀ y ∈ ys, y ≠ Eo.Term.Stuck) → (∀ z ∈ zs, z ≠ Eo.Term.Stuck) →
      (if inter then Eo.__eo_list_inter_rec (eoList xf xr ys) (eoList xf xr' zs)
       else Eo.__eo_list_diff_rec (eoList xf xr ys) (eoList xf xr' zs)) =
        eoList xf xr (selectE inter ys zs) := by
  intro ys
  induction ys with
  | nil =>
    intro zs _ _
    have hzs := eoList_ne_stuck (xf := xf) hxr' zs
    cases inter <;> simp only [eoList, selectE, Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (unfold Eo.__eo_list_diff_rec; split <;> simp_all)
    | (unfold Eo.__eo_list_inter_rec; split <;> simp_all)
  | cons y ys ih =>
    intro zs hny hnz
    have hy : y ≠ Eo.Term.Stuck := hny y (by simp)
    have hys : ∀ w ∈ ys, w ≠ Eo.Term.Stuck := fun w hw => hny w (by simp [hw])
    have hzs' : ∀ w ∈ zs.erase y, w ≠ Eo.Term.Stuck := fun w hw => hnz w (List.mem_of_mem_erase hw)
    have hne : ∀ l, eoList xf xr l ≠ Eo.Term.Stuck := eoList_ne_stuck hxr
    have hne' : ∀ l, eoList xf xr' l ≠ Eo.Term.Stuck := eoList_ne_stuck hxr'
    have hv0 : Eo.__eo_list_erase_rec (eoList xf xr' zs) y = eoList xf xr' (zs.erase y) := by
      rw [erase_rec_eoList hna' hxr' hy zs hnz, erase_eq_eraseP_term]
    have heq : Eo.__eo_eq (eoList xf xr' (zs.erase y)) (eoList xf xr' zs) =
        Eo.Term.Boolean (decide (y ∉ zs)) := by
      have hiff : eoList xf xr' zs = eoList xf xr' (zs.erase y) ↔ y ∉ zs := by
        constructor
        · intro h; rw [← eraseP_eq_self_iff, ← erase_eq_eraseP_term]
          exact (eoList_inj hna' _ _ h).symm
        · intro h; rw [List.erase_of_not_mem h]
      unfold Eo.__eo_eq
      split <;> simp_all [Eo.native_teq]
    have hrec := ih (zs.erase y) hys hzs'
    cases inter
    · simp only [Bool.false_eq_true, ite_false] at hrec ⊢
      have hstep : Eo.__eo_list_diff_rec (Eo.Term.Apply (Eo.Term.Apply xf y) (eoList xf xr ys))
          (eoList xf xr' zs) =
          Eo.__eo_prepend_if (Eo.__eo_eq (Eo.__eo_list_erase_rec (eoList xf xr' zs) y)
            (eoList xf xr' zs)) xf y
            (Eo.__eo_list_diff_rec (eoList xf xr ys) (Eo.__eo_list_erase_rec (eoList xf xr' zs) y)) := by
        rw [Eo.__eo_list_diff_rec.eq_def]; simp [hne']
      simp only [eoList]
      rw [hstep, hv0, heq, hrec]
      by_cases hyz : y ∈ zs
      · simp [hyz, Eo.__eo_prepend_if, selectE, hne]
      · simp [hyz, Eo.__eo_prepend_if, selectE, hne, eoList, List.erase_of_not_mem hyz]
    · simp only [ite_true] at hrec ⊢
      have hstep : Eo.__eo_list_inter_rec (Eo.Term.Apply (Eo.Term.Apply xf y) (eoList xf xr ys))
          (eoList xf xr' zs) =
          Eo.__eo_prepend_if (Eo.__eo_not (Eo.__eo_eq (Eo.__eo_list_erase_rec (eoList xf xr' zs) y)
            (eoList xf xr' zs))) xf y
            (Eo.__eo_list_inter_rec (eoList xf xr ys) (Eo.__eo_list_erase_rec (eoList xf xr' zs) y)) := by
        rw [Eo.__eo_list_inter_rec.eq_def]; simp [hne']
      simp only [eoList]
      rw [hstep, hv0, heq, hrec]
      by_cases hyz : y ∈ zs
      · simp [hyz, Eo.__eo_not, SmtEval.native_not, Eo.__eo_prepend_if, selectE, hne,
          eoList]
      · simp [hyz, Eo.__eo_not, SmtEval.native_not, Eo.__eo_prepend_if, selectE, hne,
          List.erase_of_not_mem hyz]


theorem selectE_mem {paired : Bool} {y : Eo.Term} :
    ∀ {xs R : List Eo.Term}, y ∈ selectE paired xs R → y ∈ xs
  | [], _, h => by simp [selectE] at h
  | x :: xs, R, h => by
    simp only [selectE, List.mem_append] at h
    rcases h with h | h
    · split at h <;> simp_all
    · exact List.mem_cons_of_mem _ (selectE_mem h)

/-- `eo::list_diff` on handles of an operator and two lists:
logos's `__eo_list_diff`. -/
theorem Store.builtin_spec_list_diff (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListDiff args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_diff xf xa xb)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListDiff 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hcat : ∀ y z, Eo.__eo_list_diff xf y z = Eo.__eo_requires (Eo.__eo_is_list xf y)
      (Eo.Term.Boolean true) (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true)
        (Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z))
          (Eo.Term.Boolean true) (Eo.__eo_list_diff_rec y z))) := fun y z => nil_eq_req xf y z _
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_diff Eo.Term.Stuck xa xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_diff xf Eo.Term.Stuck xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxb : xb = Eo.Term.Stuck
    · subst hxb
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_diff xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hcat]
        have h2 : Eo.__eo_is_list xf Eo.Term.Stuck = Eo.Term.Stuck := by
          unfold Eo.__eo_is_list; split <;> simp_all
        simp [h2, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxb, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_selection
    have hva : TermValid xa := Store.Rep.valid' hinv hb
    have hvb : TermValid xb := Store.Rep.valid' hinv hc
    step with list_pair_matching_spec n hnil s hinv h64 hrem ha hb hc hxf hxa hxb hleft
      as ⟨r, s2, hinv2, hg2, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv2, hg2⟩
    | Ok o =>
      cases o with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv2, hg2, ?_⟩
        have : Eo.__eo_list_diff xf xa xb = Eo.Term.Stuck := by
          unfold Eo.__eo_list_diff; exact hr _
        rw [this]; exact hinv2.rep_stuck
      | some p =>
        obtain ⟨xsh, ysh, nilh⟩ := p
        obtain ⟨xs, ys, xr, yall, hxs, hys, hysh, hnilh, hxl, hyl, hend, hn, hlx', hly'⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have haf := Represents.grows ha hg2
        step with multiset_select_spec (alloc.vec.Vec.deref xsh) (alloc.vec.Vec.deref ysh) false
          (by simp [alloc.vec.Vec.deref, Slice.length]; omega) h64 as ⟨kept, hkept⟩
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hall : List.Forall₂ s2.Rep (alloc.vec.Vec.deref kept).val (selectE false xs ys) := by
          have : (alloc.vec.Vec.deref kept).val = kept.val := by simp [alloc.vec.Vec.deref]
          have hm : (alloc.vec.Vec.deref ysh).val = matchL (alloc.vec.Vec.deref xsh).val yall := by
            simpa [alloc.vec.Vec.deref] using hysh
          rw [this, hkept, hm, selectL_matchL]
          exact selectL_rep hinv2 false (by simpa [alloc.vec.Vec.deref] using hxs) hys
        have hnx : ∀ y ∈ xs, y ≠ Eo.Term.Stuck := eoList_valid_elems xs (hxl ▸ hva)
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hyl ▸ hvb)
        have hnys : ∀ y ∈ selectE false xs ys, y ≠ Eo.Term.Stuck := by
          intro y hy; exact hnx y (selectE_mem hy)
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s2 haf hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hlenE : (Slice.len (alloc.vec.Vec.deref kept)).val = (selectE false xs ys).length := by
          have := hall.length_eq; simp [Slice.len] at this ⊢; omega
        apply WP.dspec_mono (list_build_loop_spec s2 h64 (alloc.vec.Vec.deref kept)
          (selectE false xs ys) hall hxf hnys hxr s2 nilh (Slice.len (alloc.vec.Vec.deref kept)) hinv2
          (Store.Grows.refl s2) haf (by omega)
          (by rw [hlenE, List.drop_length]; exact hnilh))
        rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
        refine ⟨hinv3, hg2.trans hg3, ?_⟩
        cases r3 with
        | Err e => trivial
        | Ok t =>
          simp only at hr3 ⊢
          have hval : Eo.__eo_list_diff xf xa xb = eoList xf xr (selectE false xs ys) := by
            have hrec := diff_inter_rec_eoList false hxf (is_list_nil_not_apply hn) hxr
              (is_list_nil_not_apply hn) hxr xs ys hnx hny
            simp only [Bool.false_eq_true, ite_false] at hrec
            rw [hcat, hxl, hyl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend,
              is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hend,
              get_nil_rec_eoList hxf xr xs, get_nil_rec_eoList hxf xr ys,
              get_nil_rec_at_nil hn hxr, eo_eq_of_ne_stuck hxr hxr, hrec]
            simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
          rw [hval]; exact hr3

/-- `eo::list_inter` on handles of an operator and two lists:
logos's `__eo_list_inter`. -/
theorem Store.builtin_spec_list_inter (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListInter args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_inter xf xa xb)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListInter 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hcat : ∀ y z, Eo.__eo_list_inter xf y z = Eo.__eo_requires (Eo.__eo_is_list xf y)
      (Eo.Term.Boolean true) (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true)
        (Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z))
          (Eo.Term.Boolean true) (Eo.__eo_list_inter_rec y z))) := fun y z => nil_eq_req xf y z _
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_inter Eo.Term.Stuck xa xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_inter xf Eo.Term.Stuck xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_is_list, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxb : xb = Eo.Term.Stuck
    · subst hxb
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_inter xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hcat]
        have h2 : Eo.__eo_is_list xf Eo.Term.Stuck = Eo.Term.Stuck := by
          unfold Eo.__eo_is_list; split <;> simp_all
        simp [h2, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxb, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_selection
    have hva : TermValid xa := Store.Rep.valid' hinv hb
    have hvb : TermValid xb := Store.Rep.valid' hinv hc
    step with list_pair_matching_spec n hnil s hinv h64 hrem ha hb hc hxf hxa hxb hleft
      as ⟨r, s2, hinv2, hg2, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv2, hg2⟩
    | Ok o =>
      cases o with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv2, hg2, ?_⟩
        have : Eo.__eo_list_inter xf xa xb = Eo.Term.Stuck := by
          unfold Eo.__eo_list_inter; exact hr _
        rw [this]; exact hinv2.rep_stuck
      | some p =>
        obtain ⟨xsh, ysh, nilh⟩ := p
        obtain ⟨xs, ys, xr, yall, hxs, hys, hysh, hnilh, hxl, hyl, hend, hn, hlx', hly'⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have haf := Represents.grows ha hg2
        step with multiset_select_spec (alloc.vec.Vec.deref xsh) (alloc.vec.Vec.deref ysh) true
          (by simp [alloc.vec.Vec.deref, Slice.length]; omega) h64 as ⟨kept, hkept⟩
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hall : List.Forall₂ s2.Rep (alloc.vec.Vec.deref kept).val (selectE true xs ys) := by
          have : (alloc.vec.Vec.deref kept).val = kept.val := by simp [alloc.vec.Vec.deref]
          have hm : (alloc.vec.Vec.deref ysh).val = matchL (alloc.vec.Vec.deref xsh).val yall := by
            simpa [alloc.vec.Vec.deref] using hysh
          rw [this, hkept, hm, selectL_matchL]
          exact selectL_rep hinv2 true (by simpa [alloc.vec.Vec.deref] using hxs) hys
        have hnx : ∀ y ∈ xs, y ≠ Eo.Term.Stuck := eoList_valid_elems xs (hxl ▸ hva)
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hyl ▸ hvb)
        have hnys : ∀ y ∈ selectE true xs ys, y ≠ Eo.Term.Stuck := by
          intro y hy; exact hnx y (selectE_mem hy)
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s2 haf hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hlenE : (Slice.len (alloc.vec.Vec.deref kept)).val = (selectE true xs ys).length := by
          have := hall.length_eq; simp [Slice.len] at this ⊢; omega
        apply WP.dspec_mono (list_build_loop_spec s2 h64 (alloc.vec.Vec.deref kept)
          (selectE true xs ys) hall hxf hnys hxr s2 nilh (Slice.len (alloc.vec.Vec.deref kept)) hinv2
          (Store.Grows.refl s2) haf (by omega)
          (by rw [hlenE, List.drop_length]; exact hnilh))
        rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
        refine ⟨hinv3, hg2.trans hg3, ?_⟩
        cases r3 with
        | Err e => trivial
        | Ok t =>
          simp only at hr3 ⊢
          have hval : Eo.__eo_list_inter xf xa xb = eoList xf xr (selectE true xs ys) := by
            have hrec := diff_inter_rec_eoList true hxf (is_list_nil_not_apply hn) hxr
              (is_list_nil_not_apply hn) hxr xs ys hnx hny
            simp only [ite_true] at hrec
            rw [hcat, hxl, hyl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend,
              is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hend,
              get_nil_rec_eoList hxf xr xs, get_nil_rec_eoList hxf xr ys,
              get_nil_rec_at_nil hn hxr, eo_eq_of_ne_stuck hxr hxr, hrec]
            simp [hn, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
          rw [hval]; exact hr3


/-! ## `eo::list_minclude` -/

-- logos's `eo::List` constructors, as the generated cases name them.
set_option linter.internalConstructors false

/-- `eo::List` lists: the elements under `__eo_List_cons`, ending in
`__eo_List_nil`. -/
abbrev elemsL (ys : List Eo.Term) : Eo.Term := eoList Eo.Term.__eo_List_cons Eo.Term.__eo_List_nil ys

theorem list_nil_not_apply : ∀ g a c, Eo.Term.__eo_List_nil ≠ Eo.Term.Apply (Eo.Term.Apply g a) c := by
  intro g a c h; cases h

theorem list_nil_ne_stuck : Eo.Term.__eo_List_nil ≠ Eo.Term.Stuck := by intro h; cases h

/-- logos's `get_elements_rec`: the elements as an `eo::List`. -/
theorem get_elements_rec_eoList {xf xr : Eo.Term} (hxf : xf ≠ Eo.Term.Stuck)
    (hna : ∀ g a c, xr ≠ Eo.Term.Apply (Eo.Term.Apply g a) c) (hxr : xr ≠ Eo.Term.Stuck) :
    ∀ ys : List Eo.Term, Eo.__eo_get_elements_rec (eoList xf xr ys) = elemsL ys
  | [] => by
    simp only [eoList, elemsL]
    unfold Eo.__eo_get_elements_rec
    split <;> simp_all
  | y :: ys => by
    have hne : ∀ l, elemsL l ≠ Eo.Term.Stuck := eoList_ne_stuck list_nil_ne_stuck
    simp only [eoList, elemsL]
    rw [Eo.__eo_get_elements_rec.eq_def]
    simp only [get_elements_rec_eoList hxf hna hxr ys]
    simp [Eo.__eo_mk_apply, hne, elemsL]

theorem minclude_rec_false {y z : Eo.Term} (hy : y ≠ Eo.Term.Stuck) (hz : z ≠ Eo.Term.Stuck) :
    Eo.__eo_list_minclude_rec y z (Eo.Term.Boolean false) = Eo.Term.Boolean false := by
  unfold Eo.__eo_list_minclude_rec; split <;> simp_all

/-- logos's `list_minclude_rec` on two `eo::List`s: `minclL`. -/
theorem minclude_rec_eoList :
    ∀ (B A : List Eo.Term), (∀ a ∈ A, a ≠ Eo.Term.Stuck) → (∀ b ∈ B, b ≠ Eo.Term.Stuck) →
      Eo.__eo_list_minclude_rec (elemsL A) (elemsL B) (Eo.Term.Boolean true) =
        Eo.Term.Boolean (minclL A B)
  | [], A, _, _ => by
    have hA : elemsL A ≠ Eo.Term.Stuck := eoList_ne_stuck list_nil_ne_stuck A
    simp only [elemsL, eoList, minclL]
    unfold Eo.__eo_list_minclude_rec; split <;> simp_all
  | x :: B, A, hA, hB => by
    have hx : x ≠ Eo.Term.Stuck := hB x (by simp)
    have hB' : ∀ b ∈ B, b ≠ Eo.Term.Stuck := fun b hb => hB b (by simp [hb])
    have hA' : ∀ a ∈ A.erase x, a ≠ Eo.Term.Stuck := fun a ha => hA a (List.mem_of_mem_erase ha)
    have hne : ∀ l, elemsL l ≠ Eo.Term.Stuck := eoList_ne_stuck list_nil_ne_stuck
    have hv0 : Eo.__eo_list_erase_rec (elemsL A) x = elemsL (A.erase x) := by
      rw [erase_rec_eoList list_nil_not_apply list_nil_ne_stuck hx A hA, erase_eq_eraseP_term]
    have heq : Eo.__eo_not (Eo.__eo_eq (elemsL (A.erase x)) (elemsL A)) =
        Eo.Term.Boolean (decide (x ∈ A)) := by
      have hiff : elemsL A = elemsL (A.erase x) ↔ x ∉ A := by
        constructor
        · intro h; rw [← eraseP_eq_self_iff, ← erase_eq_eraseP_term]
          exact (eoList_inj list_nil_not_apply _ _ h).symm
        · intro h; rw [List.erase_of_not_mem h]
      have : Eo.__eo_eq (elemsL (A.erase x)) (elemsL A) = Eo.Term.Boolean (decide (x ∉ A)) := by
        unfold Eo.__eo_eq; split <;> simp_all [Eo.native_teq]
      rw [this]; simp [Eo.__eo_not, SmtEval.native_not]
    have hstep : Eo.__eo_list_minclude_rec (elemsL A) (elemsL (x :: B)) (Eo.Term.Boolean true) =
        Eo.__eo_list_minclude_rec (Eo.__eo_list_erase_rec (elemsL A) x) (elemsL B)
          (Eo.__eo_not (Eo.__eo_eq (Eo.__eo_list_erase_rec (elemsL A) x) (elemsL A))) := by
      rw [Eo.__eo_list_minclude_rec.eq_def]; simp [hne, elemsL, eoList]
    rw [hstep, hv0, heq]
    by_cases hxA : x ∈ A
    · rw [decide_eq_true hxA, minclude_rec_eoList B (A.erase x) hA' hB']
      simp [minclL, hxA]
    · rw [decide_eq_false hxA, minclude_rec_false (hne _) (hne _)]
      simp [minclL, hxA]

/-- A handle's count among handles is its term's count among their terms. -/
theorem count_rep {s : Store} (hinv : s.Inv) {t : Term} {y : Eo.Term} (ht : s.Rep t y) :
    ∀ {ts : List Term} {ys : List Eo.Term}, List.Forall₂ s.Rep ts ys → ts.count t = ys.count y
  | _, _, .nil => by simp
  | _, _, .cons (a := u) (b := z) h hs => by
    rw [List.count_cons, List.count_cons, count_rep hinv ht hs]
    have : (u == t) = (z == y) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact (Store.Rep.eq_iff hinv h ht)
    rw [this]

/-- The runtime's inclusion test over handles is logos's over terms. -/
theorem eraseAll_rep {s : Store} (hinv : s.Inv) {xsh ysh : List Term} {xs ys : List Eo.Term}
    (hx : List.Forall₂ s.Rep xsh xs) (hy : List.Forall₂ s.Rep ysh ys) :
    (eraseAll ysh xsh = []) ↔ minclL xs ys = true := by
  rw [show eraseAll ysh xsh = eraseAllG ysh xsh from rfl, eraseAll_nil_iff, minclL_iff]
  constructor
  · intro h τ
    by_cases hτ : τ ∈ ys
    · obtain ⟨t, -, ht⟩ : ∃ t ∈ ysh, s.Rep t τ := by
        obtain ⟨k, hk, hkτ⟩ := List.mem_iff_getElem.mp hτ
        have hl := hy.length_eq
        refine ⟨ysh[k]'(by omega), List.getElem_mem _, ?_⟩
        rw [← hkτ]; exact List.forall₂_iff_get.mp hy |>.2 k (by omega) hk
      rw [← count_rep hinv ht hy, ← count_rep hinv ht hx]; exact h t
    · simp [List.count_eq_zero_of_not_mem hτ]
  · intro h t
    by_cases ht : t ∈ ysh
    · obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht
      have hl := hy.length_eq
      have hr : s.Rep t (ys[k]'(by omega)) := by
        rw [← hkt]; exact List.forall₂_iff_get.mp hy |>.2 k hk (by omega)
      rw [count_rep hinv hr hy, count_rep hinv hr hx]; exact h _
    · simp [List.count_eq_zero_of_not_mem ht]


/-- `eo::list_minclude` on handles of an operator and two lists:
logos's `__eo_list_minclude`. -/
theorem Store.builtin_spec_list_minclude (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListMinclude args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_minclude xf xa xb)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListMinclude 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hcat : ∀ y z, Eo.__eo_list_minclude xf y z = Eo.__eo_requires (Eo.__eo_is_list xf y)
      (Eo.Term.Boolean true) (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true)
        (Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z))
          (Eo.Term.Boolean true) (Eo.__eo_list_minclude_rec
      (Eo.__eo_requires (Eo.__eo_is_list xf y) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec y))
      (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec z))
      (Eo.Term.Boolean true)))) := fun y z => nil_eq_req xf y z _
  have hreqS : ∀ c y, c ≠ Eo.Term.Boolean true →
      Eo.__eo_requires c (Eo.Term.Boolean true) y = Eo.Term.Stuck := by
    intro c y hc; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, hc]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    have hstuck : ∀ {g} y z, (Eo.__eo_get_nil_rec g y = Eo.Term.Stuck ∨
        Eo.__eo_get_nil_rec g z = Eo.Term.Stuck) → Eo.__eo_list_minclude g y z = Eo.Term.Stuck := by
      intro g y z h
      have heS : ∀ t, Eo.__eo_eq t Eo.Term.Stuck = Eo.Term.Stuck := by intro t; cases t <;> rfl
      have hSe : ∀ t, Eo.__eo_eq Eo.Term.Stuck t = Eo.Term.Stuck := fun _ => rfl
      show Eo.__eo_requires (Eo.__eo_eq (Eo.__eo_get_nil_rec g y) (Eo.__eo_get_nil_rec g z)) _ _ = _
      rcases h with h | h <;> rw [h] <;>
        simp [heS, hSe, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq]
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_minclude Eo.Term.Stuck xa xb = Eo.Term.Stuck :=
        hstuck _ _ (Or.inl (by unfold Eo.__eo_get_nil_rec; rfl))
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_minclude xf Eo.Term.Stuck xb = Eo.Term.Stuck :=
        hstuck _ _ (Or.inl (by unfold Eo.__eo_get_nil_rec; split <;> simp_all))
      rw [this]; exact hinv.rep_stuck
    by_cases hxb : xb = Eo.Term.Stuck
    · subst hxb
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_minclude xf xa Eo.Term.Stuck = Eo.Term.Stuck :=
        hstuck _ _ (Or.inr (by unfold Eo.__eo_get_nil_rec; split <;> simp_all))
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxb, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_inclusion
    have hva : TermValid xa := Store.Rep.valid' hinv hb
    have hvb : TermValid xb := Store.Rep.valid' hinv hc
    step with list_pair_spec n hnil s hinv h64 hrem ha hb hc hxf hxa hxb hleft
      as ⟨r, s2, hinv2, hg2, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv2, hg2⟩
    | Ok o =>
      cases o with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv2, hg2, ?_⟩
        have : Eo.__eo_list_minclude xf xa xb = Eo.Term.Stuck := by
          unfold Eo.__eo_list_minclude; exact hr _
        rw [this]; exact hinv2.rep_stuck
      | some p =>
        obtain ⟨xsh, ysh, nilh⟩ := p
        obtain ⟨xs, ys, xr, hxs, hys, hnilh, hxl, hyl, hend, hn, hlx', hly'⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with multiset_inclusion_spec (alloc.vec.Vec.deref xsh) (alloc.vec.Vec.deref ysh)
          (by simp [alloc.vec.Vec.deref, Slice.length]; omega) h64 as ⟨foreign, contained, hfor, hcon⟩
        simp only [Bool.false_eq_true, ite_false]
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hnx : ∀ y ∈ xs, y ≠ Eo.Term.Stuck := eoList_valid_elems xs (hxl ▸ hva)
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hyl ▸ hvb)
        have hcm : contained = minclL xs ys := by
          have h := eraseAll_rep hinv2 (by simpa [alloc.vec.Vec.deref] using hxs)
            (by simpa [alloc.vec.Vec.deref] using hys)
          rw [hcon]
          simp only [alloc.vec.Vec.deref] at h ⊢
          cases hm : minclL xs ys
          · apply decide_eq_false; intro e; have := h.mp (by simpa using e); simp_all
          · simpa using h.mpr hm
        have hval : Eo.__eo_list_minclude xf xa xb = Eo.Term.Boolean (minclL xs ys) := by
          have hlx : Eo.__eo_is_list xf xa = Eo.Term.Boolean true := by
            rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend]; simp [hn]
          have hly : Eo.__eo_is_list xf xb = Eo.Term.Boolean true := by
            rw [hyl, is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hend]; simp [hn]
          have hreqT : ∀ y, Eo.__eo_requires (Eo.Term.Boolean true) (Eo.Term.Boolean true) y = y := by
            intro y; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
          rw [hcat, hlx, hly, hxl, hyl, get_nil_rec_eoList hxf xr xs,
            get_nil_rec_eoList hxf xr ys, get_nil_rec_at_nil hn hxr, eo_eq_of_ne_stuck hxr hxr]
          simp only [decide_true, hreqT]
          rw [get_elements_rec_eoList hxf (is_list_nil_not_apply hn) hxr,
            get_elements_rec_eoList hxf (is_list_nil_not_apply hn) hxr,
            minclude_rec_eoList ys xs hnx hny]
        unfold Store.boolean
        apply WP.dspec_mono (Store.literal_boolean_spec s2 contained hinv2 h64)
        rintro ⟨r3, s3⟩ ⟨hinv3, hg3, hr3⟩
        refine ⟨hinv3, hg2.trans hg3, ?_⟩
        cases r3 with
        | Err e => trivial
        | Ok t => simp only at hr3 ⊢; rw [hval, ← hcm]; exact hr3


/-- A handle of `xs` that is none of `ys`: a term of `xs` that is none of
theirs. -/
theorem foreign_rep {s : Store} (hinv : s.Inv) {ysh : List Term} {ys : List Eo.Term}
    (hy : List.Forall₂ s.Rep ysh ys) :
    ∀ {xsh : List Term} {xs : List Eo.Term}, List.Forall₂ s.Rep xsh xs →
      ((∃ x ∈ xsh, x ∉ ysh) ↔ (∃ x ∈ xs, x ∉ ys))
  | _, _, .nil => by simp
  | _, _, .cons (a := x) (b := τ) h hs => by
    have hm := rep_mem_iff hinv h hy
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [foreign_rep hinv hy hs, hm]

/-- `eo::list_meq` on handles of an operator and two lists:
logos's `__eo_list_meq`. -/
theorem Store.builtin_spec_list_meq_core (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hlo : NotLeftNested xf ∨ LeftOp xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListMeq args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_meq xf xa xb)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListMeq 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  have hcat : ∀ y z, Eo.__eo_list_meq xf y z = Eo.__eo_requires
      (Eo.__eo_eq (Eo.__eo_get_nil_rec xf y) (Eo.__eo_get_nil_rec xf z)) (Eo.Term.Boolean true)
      (Eo.__eo_and
      (Eo.__eo_list_minclude_rec
        (Eo.__eo_requires (Eo.__eo_is_list xf y) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec y))
        (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec z))
        (Eo.Term.Boolean true))
      (Eo.__eo_list_minclude_rec
        (Eo.__eo_requires (Eo.__eo_is_list xf z) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec z))
        (Eo.__eo_requires (Eo.__eo_is_list xf y) (Eo.Term.Boolean true) (Eo.__eo_get_elements_rec y))
        (Eo.Term.Boolean true))) := fun _ _ => rfl
  have hreqS : ∀ c y, c ≠ Eo.Term.Boolean true →
      Eo.__eo_requires c (Eo.Term.Boolean true) y = Eo.Term.Stuck := by
    intro c y hc; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, hc]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_meq Eo.Term.Stuck xa xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, Eo.__eo_get_nil_rec, Eo.__eo_eq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_meq xf Eo.Term.Stuck xb = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, Eo.__eo_get_nil_rec, Eo.__eo_eq]
      rw [this]; exact hinv.rep_stuck
    by_cases hxb : xb = Eo.Term.Stuck
    · subst hxb
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_meq xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        rw [hcat]; simp [Eo.__eo_list_minclude_rec, Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, Eo.__eo_is_list, Eo.__eo_and, Eo.__eo_get_nil_rec, Eo.__eo_eq]
      rw [this]; exact hinv.rep_stuck
    simp only [hxf, hxa, hxb, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_inclusion
    have hva : TermValid xa := Store.Rep.valid' hinv hb
    have hvb : TermValid xb := Store.Rep.valid' hinv hc
    step with list_pair_meq_spec' n hnil s hinv h64 hrem ha hb hc hxf hxa hxb hlo
      as ⟨r, s2, hinv2, hg2, hr⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hinv2, hg2⟩
    | Ok o =>
      cases o with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Store.stuck_eq,
          WP.dspec_ok, WP.uncurry'_pair]
        refine ⟨hinv2, hg2, ?_⟩
        rw [hr]; exact hinv2.rep_stuck
      | some p =>
        obtain ⟨xsh, ysh, nilh⟩ := p
        obtain ⟨hleft, xs, ys, xr, hxs, hys, hnilh, hxl, hyl, hend, hn, hlx', hly'⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with multiset_inclusion_spec (alloc.vec.Vec.deref xsh) (alloc.vec.Vec.deref ysh)
          (by simp [alloc.vec.Vec.deref, Slice.length]; omega) h64 as ⟨foreign, contained, hfor, hcon⟩
        simp only [ite_true]
        have hxr : xr ≠ Eo.Term.Stuck := by
          intro h; subst h; revert hn; unfold Eo.__eo_is_list_nil; split <;> simp_all
        have hnx : ∀ y ∈ xs, y ≠ Eo.Term.Stuck := eoList_valid_elems xs (hxl ▸ hva)
        have hny : ∀ y ∈ ys, y ≠ Eo.Term.Stuck := eoList_valid_elems ys (hyl ▸ hvb)
        have hxs' : List.Forall₂ s2.Rep xsh.val xs := by simpa [alloc.vec.Vec.deref] using hxs
        have hys' : List.Forall₂ s2.Rep ysh.val ys := by simpa [alloc.vec.Vec.deref] using hys
        have hcm : contained = minclL xs ys := by
          have h := eraseAll_rep hinv2 hxs' hys'
          rw [hcon]
          simp only [alloc.vec.Vec.deref] at h ⊢
          cases hm : minclL xs ys
          · apply decide_eq_false; intro e; have := h.mp (by simpa using e); simp_all
          · simpa using h.mpr hm
        have hfm : foreign = decide (∃ x ∈ xs, x ∉ ys) := by
          rw [hfor]
          simp only [alloc.vec.Vec.deref]
          congr 1
          apply propext
          simpa using foreign_rep hinv2 hys' hxs'
        have hval : Eo.__eo_list_meq xf xa xb = Eo.Term.Boolean (minclL xs ys && minclL ys xs) := by
          have hlx : Eo.__eo_is_list xf xa = Eo.Term.Boolean true := by
            rw [hxl, is_list_eoList xs hxf (by rw [← hxl]; exact hxa) hend]; simp [hn]
          have hly : Eo.__eo_is_list xf xb = Eo.Term.Boolean true := by
            rw [hyl, is_list_eoList ys hxf (by rw [← hyl]; exact hxb) hend]; simp [hn]
          have hreqT : ∀ y, Eo.__eo_requires (Eo.Term.Boolean true) (Eo.Term.Boolean true) y = y := by
            intro y; simp [Eo.__eo_requires, SmtEval.native_ite, Eo.native_teq, SmtEval.native_not]
          have hgn : Eo.__eo_eq (Eo.__eo_get_nil_rec xf xa) (Eo.__eo_get_nil_rec xf xb) =
              Eo.Term.Boolean true := by
            rw [hxl, hyl, get_nil_rec_eoList hxf, get_nil_rec_eoList hxf, get_nil_rec_at_nil hn hxr,
              eo_eq_of_ne_stuck hxr hxr]
            simp
          rw [hcat, hgn, hreqT, hlx, hly, hreqT, hreqT, hxl, hyl,
            get_elements_rec_eoList hxf (is_list_nil_not_apply hn) hxr,
            get_elements_rec_eoList hxf (is_list_nil_not_apply hn) hxr,
            minclude_rec_eoList ys xs hnx hny, minclude_rec_eoList xs ys hny hnx]
          simp [Eo.__eo_and, SmtEval.native_and]
        have hcnt := (minclL_iff xs ys)
        have hcnt' := (minclL_iff ys xs)
        have hbool : ∀ (b : Bool) (s3 : Store), s3.Inv → s.Grows s3 →
            b = (minclL xs ys && minclL ys xs) →
            Store.boolean s3 b ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
              match r with
              | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_meq xf xa xb)
              | core.result.Result.Err _ => True ⦄div := by
          intro b s3 hinv3 hg3 hb
          unfold Store.boolean
          apply WP.dspec_mono (Store.literal_boolean_spec s3 b hinv3 h64)
          rintro ⟨r4, s4⟩ ⟨hinv4, hg4, hr4⟩
          refine ⟨hinv4, hg3.trans hg4, ?_⟩
          cases r4 with
          | Err e => trivial
          | Ok t => simp only at hr4 ⊢; rw [hval, ← hb]; exact hr4
        by_cases hf : foreign = true
        · simp only [hf, ite_true]
          apply hbool false s2 hinv2 hg2
          rw [hfm] at hf
          obtain ⟨x, hx, hxy⟩ := of_decide_eq_true hf
          have : minclL ys xs = false := by
            cases h : minclL ys xs
            · rfl
            · have h1 := (hcnt'.mp h) x
              rw [List.count_eq_zero_of_not_mem hxy] at h1
              have h2 := List.count_pos_iff.mpr hx
              omega
          simp [this]
        · simp only [Bool.not_eq_true] at hf
          simp only [hf, Bool.false_eq_true, ite_false]
          have hfalse : ¬ ∃ x ∈ xs, x ∉ ys := by
            rw [hfm] at hf; exact of_decide_eq_false hf
          by_cases hcn : contained = true
          · simp only [hcn, ite_true]
            have hc' : minclL xs ys = true := by rw [← hcm]; exact hcn
            step with list_parts_spec n hnil s2 hinv2 h64 (hg2.rem hrem) (Represents.grows ha hg2)
              (Represents.grows hc hg2) hleft as ⟨r4, s4, hinv4, hg4, hr4⟩
            cases r4 with
            | Err e =>
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              exact ⟨hinv4, hg2.trans hg4⟩
            | Ok o4 =>
              cases o4 with
              | none =>
                simp only [Std.bind_ok, WP.dspec_ok,
                  WP.uncurry'_pair]
                exact ⟨hinv4, hg2.trans hg4, trivial⟩
              | some p4 =>
                obtain ⟨ys1, rest1⟩ := p4
                obtain ⟨ys2, yr2, hys1, -, hyl2, hend2, -, -⟩ := hr4
                simp only [Std.bind_ok]
                obtain ⟨hyy, -⟩ := eoList_inj2 hend hend2 ys ys2 (hyl.symm.trans hyl2)
                subst hyy
                apply hbool _ s4 hinv4 (hg2.trans hg4)
                have hl1 : xsh.val.length = xs.length := hxs'.length_eq
                have hl2 : ys1.val.length = ys.length := hys1.length_eq
                have key : xs.length = ys.length ↔ minclL ys xs = true := by
                  rw [hcnt']
                  constructor
                  · intro hl; exact ((meq_iff xs ys).mp ⟨hfalse, hcnt.mp hc', hl⟩).2
                  · intro h; exact ((meq_iff xs ys).mpr ⟨hcnt.mp hc', h⟩).2.2
                rw [hc', Bool.true_and]
                cases hm : minclL ys xs
                · apply decide_eq_false
                  intro e
                  have : xs.length = ys.length := by
                    have := congrArg (·.val) e; simp [alloc.vec.Vec.len] at this; omega
                  have := key.mp this; simp_all
                · apply decide_eq_true
                  apply UScalar.eq_of_val_eq
                  have := key.mpr hm
                  simp [alloc.vec.Vec.len]; omega
          · simp only [Bool.not_eq_true] at hcn
            simp only [hcn, Bool.false_eq_true, ite_false]
            apply hbool false s2 hinv2 hg2
            have : minclL xs ys = false := by rw [← hcm]; exact hcn
            simp [this]

/-! ## `eo::list_repeat`

`count` copies of the element onto `f`'s nil at its type, as
`eo::list_singleton_intro` builds one; logos's `list_repeat_rec` puts them
with its guarded application, so a stuck nil makes the list stuck, as in
the runtime. A count that is no numeral in `[0, 2^32)` is stuck; one past
the call limit is the runtime's error. -/


/-- `eo::list_meq` of an operator that does not nest to the left. -/
theorem Store.builtin_spec_list_meq (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n)
    (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListMeq args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_meq xf xa xb)
      | core.result.Result.Err _ => True ⦄div :=
  Store.builtin_spec_list_meq_core n hnil s args hargs ha hb hc hinv h64 hrem (Or.inl hleft)

/-- `eo::list_meq` of any operator, a constant or not (`$aci_norm_eq`'s
`f`): one that nests to the left has no lists (`not_left_or_left_op`). -/
theorem Store.builtin_spec_list_meq_any (n : Nat) (hnil : IsListNilSpec n) (s : Store)
    (args : Slice Term) {a b c : Term} {xf xa xb : Eo.Term} (hargs : args.val = [a, b, c])
    (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xb)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListMeq args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_meq xf xa xb)
      | core.result.Result.Err _ => True ⦄div :=
  Store.builtin_spec_list_meq_core n hnil s args hargs ha hb hc hinv h64 hrem
    (not_left_or_left_op xf)

theorem list_repeat_rec_zero {xf xa : Eo.Term} (hf : xf ≠ Eo.Term.Stuck)
    (ha : xa ≠ Eo.Term.Stuck) :
    Eo.__eo_list_repeat_rec xf xa 0 = Eo.__eo_nil xf (Eo.__eo_typeof xa) := by
  unfold Eo.__eo_list_repeat_rec; split <;> simp_all

theorem list_repeat_rec_succ {xf xa : Eo.Term} (hf : xf ≠ Eo.Term.Stuck)
    (ha : xa ≠ Eo.Term.Stuck) (k : Nat) :
    Eo.__eo_list_repeat_rec xf xa (k + 1) =
      Eo.__eo_mk_apply (Eo.Term.Apply xf xa) (Eo.__eo_list_repeat_rec xf xa k) := by
  conv => lhs; unfold Eo.__eo_list_repeat_rec
  split <;> simp_all

/-- `list_build_loop` over copies of one element, onto a nil that may be
stuck: logos's `list_repeat_rec`. -/
theorem list_build_loop_repeat_spec (s0 : Store) (h64 : Platform64) {fh eh : Term}
    {xf xe : Eo.Term} (elems : Slice Term) (k : Nat) (hel : elems.val = List.replicate k eh)
    (hnf : xf ≠ Eo.Term.Stuck) (hne : xe ≠ Eo.Term.Stuck) (he0 : s0.Rep eh xe) :
    ∀ (s : Store) (lh : Term) (i : Std.Usize), s.Inv → s0.Grows s → s.Rep fh xf →
      i.val ≤ k → s.Rep lh (Eo.__eo_list_repeat_rec xf xe (k - i.val)) →
      generated.part0.Store.list_build_loop s fh elems false lh i ⦃ r s' =>
        s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_repeat_rec xf xe k)
        | core.result.Result.Err _ => True ⦄div := by
  have hlen : elems.val.length = k := by simp [hel]
  apply generated.part0.Store.list_build_loop.fixpoint_induct fh elems false
    (motive := fun loop => ∀ (s : Store) (lh : Term) (i : Std.Usize), s.Inv → s0.Grows s →
      s.Rep fh xf → i.val ≤ k → s.Rep lh (Eo.__eo_list_repeat_rec xf xe (k - i.val)) →
      loop s lh i ⦃ r s' =>
        s'.Inv ∧ s.Grows s' ∧
        match r with
        | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_repeat_rec xf xe k)
        | core.result.Result.Err _ => True ⦄div)
  · prove_adm
  · intro loop ih s lh i hinv hg hf hi hl
    simp only
    split
    · rename_i hpos
      step as ⟨i1, hi1⟩
      have hi1lt : i1.val < elems.val.length := by rw [hlen]; scalar_tac
      step as ⟨t, ht⟩
      have hte : t = eh := by
        rw [ht]; simp [hel]
      subst hte
      step with list_cons_mk_spec s hinv h64 hf (Represents.grows he0 hg) hl hnf hne
        as ⟨r, s1, hinv1, hg1, hr⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hinv1, hg1⟩
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have hk : k - i1.val = (k - i.val) + 1 := by scalar_tac
        have hv : s1.Rep v (Eo.__eo_list_repeat_rec xf xe (k - i1.val)) := by
          rw [hk, list_repeat_rec_succ hnf hne]; exact hr
        apply WP.dspec_mono (ih s1 v i1 hinv1 (hg.trans hg1) (Represents.grows hf hg1)
          (by scalar_tac) hv)
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        exact ⟨hinv2, hg1.trans hg2, hr2⟩
    · rename_i hz
      have hi0 : i.val = 0 := by scalar_tac
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      simpa [hi0] using hl

/-- `eo::list_repeat` on handles of an operator constant, an element and a
count: logos's `__eo_list_repeat` (or an error, past the call limit). -/
theorem Store.builtin_spec_list_repeat (n : Nat) (htyp : TypeofSpec n) (hnl : NilSpec n)
    (s : Store) (args : Slice Term) {a b c : Term} {xf xa xc : Eo.Term}
    (hargs : args.val = [a, b, c]) (ha : s.Rep a xf) (hb : s.Rep b xa) (hc : s.Rep c xc)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (hleft : NotLeftNested xf) :
    generated.part0.Store.builtin_list s kind.EvalOp.ListRepeat args ⦃ r s' =>
      s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => s'.Rep t (Eo.__eo_list_repeat xf xa xc)
      | core.result.Result.Err _ => True ⦄div := by
  have hlen : Slice.len args = 3#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hargs]
  have htakes : Store.takes kind.EvalOp.ListRepeat 3#usize = ok true := by
    simp [Store.takes, kind.EvalOp.is_nary]
  unfold generated.part0.Store.builtin_list
  simp only [hlen, htakes, Std.bind_ok, ite_true]
  unfold Store.check_handles
  step with Store.check_handles_loop_spec s args 0#usize as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hinv, Store.Grows.refl s⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with Store.any_stuck_three hargs ha hb hc as ⟨b1, hb1⟩
    subst hb1
    by_cases hxf : xf = Eo.Term.Stuck
    · subst hxf
      simp only [decide_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok, WP.dspec_ok,
        WP.uncurry'_pair]
      exact ⟨hinv, Store.Grows.refl s, by simpa [Eo.__eo_list_repeat] using hinv.rep_stuck⟩
    by_cases hxa : xa = Eo.Term.Stuck
    · subst hxa
      simp only [decide_true, Bool.or_true, Bool.true_or, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      have : Eo.__eo_list_repeat xf Eo.Term.Stuck xc = Eo.Term.Stuck := by
        unfold Eo.__eo_list_repeat; split <;> simp_all
      exact ⟨hinv, Store.Grows.refl s, by rw [this]; exact hinv.rep_stuck⟩
    by_cases hxc : xc = Eo.Term.Stuck
    · subst hxc
      simp only [decide_true, Bool.or_true, ite_true, Store.stuck_eq, Std.bind_ok,
        WP.dspec_ok, WP.uncurry'_pair]
      have : Eo.__eo_list_repeat xf xa Eo.Term.Stuck = Eo.Term.Stuck := by
        unfold Eo.__eo_list_repeat; split <;> simp_all
      exact ⟨hinv, Store.Grows.refl s, by rw [this]; exact hinv.rep_stuck⟩
    simp only [hxf, hxa, hxc, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    unfold generated.part0.Store.list_builtin
    have h0 : Slice.index_usize args 0#usize = ok a := by simp [Slice.index_usize, hargs]
    have h1 : Slice.index_usize args 1#usize = ok b := by simp [Slice.index_usize, hargs]
    have h2 : Slice.index_usize args 2#usize = ok c := by simp [Slice.index_usize, hargs]
    simp only [h0, h1, h2, Std.bind_ok]
    unfold generated.part0.Store.list_repeat
    obtain ⟨o, ho, hov⟩ := Store.object_index_rep hc
    simp only [ho, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases o with
    | none =>
      simp only [Store.stuck_eq, Std.bind_ok, WP.dspec_ok, WP.uncurry'_pair]
      refine ⟨hinv, Store.Grows.refl s, ?_⟩
      have : Eo.__eo_list_repeat xf xa xc = Eo.Term.Stuck := by
        cases xc
        case Numeral i =>
          have h := hov i rfl
          unfold Eo.__eo_list_repeat
          split <;> simp_all [SmtEval.native_ite, SmtEval.native_and, SmtEval.native_zleq,
            SmtEval.native_zlt]
        all_goals (unfold Eo.__eo_list_repeat; split <;> simp_all)
      rw [this]; exact hinv.rep_stuck
    | some k =>
      obtain ⟨i, rfl, hki⟩ := hov
      have hrep : Eo.__eo_list_repeat xf xa (Eo.Term.Numeral i) =
          Eo.__eo_list_repeat_rec xf xa k.val := by
        have hk : i.toNat = k.val := by omega
        have hc : SmtEval.native_and (SmtEval.native_zleq 0 i) (SmtEval.native_zlt i 4294967296)
            = true := by
          simp only [SmtEval.native_and, SmtEval.native_zleq, SmtEval.native_zlt,
            Bool.and_eq_true, decide_eq_true_eq]
          have hb := k.hBounds
          rw [show UScalarTy.U32.numBits = 32 from rfl] at hb
          have hb' : k.val < 4294967296 := by simpa using hb
          subst hki
          exact ⟨by positivity, by exact_mod_cast hb'⟩
        unfold Eo.__eo_list_repeat
        split
        · simp_all
        · simp_all
        · rename_i heq
          simp only [Eo.Term.Numeral.injEq] at heq
          subst heq
          rw [hc]; simp [SmtEval.native_ite, SmtEval.native_int_to_nat, hk]
        · simp_all
      rw [hrep]
      simp only [lift, Std.bind_ok]
      split
      · simp only [WP.dspec_ok, WP.uncurry'_pair]
        exact ⟨hinv, Store.Grows.refl s, trivial⟩
      step with list_nil_for_spec n htyp hnl s hinv h64 hrem ha hb as ⟨r1, s1, hinv1, hg1, hr1⟩
      cases r1 with
      | Err e =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hinv1, hg1⟩
      | Ok z =>
        simp only [Std.bind_ok]
        step with alloc.vec.from_elem_spec Term.Insts.CoreCloneClone b
          (UScalar.cast UScalarTy.Usize k) rfl as ⟨elems, hel, hlen'⟩
        have hkv : (UScalar.cast UScalarTy.Usize k).val = k.val := by scalar_tac
        rw [hkv] at hel
        unfold generated.part0.Store.list_build
        rw [is_left_assoc_false s1 (Represents.grows ha hg1) hleft]
        simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        have hd : (alloc.vec.Vec.deref elems).val = List.replicate k.val b := by
          simp [alloc.vec.Vec.deref, hel]
        have hlenE : (Slice.len (alloc.vec.Vec.deref elems)).val = k.val := by
          simp [Slice.len, hd]
        apply WP.dspec_mono (list_build_loop_repeat_spec s1 h64 (alloc.vec.Vec.deref elems) k.val
          hd hxf hxa (Represents.grows hb hg1) s1 z _ hinv1 (Store.Grows.refl s1)
          (Represents.grows ha hg1) (by omega)
          (by rw [hlenE, Nat.sub_self, list_repeat_rec_zero hxf hxa]; exact hr1))
        rintro ⟨r2, s2⟩ ⟨hinv2, hg2, hr2⟩
        exact ⟨hinv2, hg1.trans hg2, hr2⟩

end pathos_compiled_checker
