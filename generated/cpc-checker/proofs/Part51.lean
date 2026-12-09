module
public import $PROOFS$.Head
public import $CHECKER$
public import $CALC$.Logos
import all $CALC$.Logos
public import $CALC$.SmtTranslate
import all $CALC$.SmtTranslate
public import $CALC$.SmtModel
import all $CALC$.SmtModel
public import $CMD_TRANSLATION$
import all $CMD_TRANSLATION$
public import $CASES$
import all $CASES$
public import PathosProofs.Generated

/-!
# The proofs about the generated functions

Written by Ethos's rust-meta with the functions: for each program, that its
Rust computes what logos's function of the same name does. Do not edit.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 8000

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result
open Eo hiding Term
open Smtm
open generated generated.part0 generated.part1 generated.part2 generated.part3 generated.part4 generated.part5 generated.part6 generated.part7 generated.part8 generated.part9 generated.part10 generated.part11 generated.part12 generated.part13

theorem case_0_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = some (__eo_translatable_args_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fargs_5ffrom
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_args_from.case_0
  case_done hinv1 hG with h_a0 in EoCases.__eo_translatable_args_from.case_0 using

/-- Case 0 of `$eo_translatable_args_from`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_0_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = some (__eo_translatable_args_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5ftranslatable_5fargs_5ffrom
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fal_2enil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CArgList.nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CArgList, Embed.enc_CArgList])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_args_from.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5ftranslatable_5fargs_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

theorem case_1_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = some (__eo_translatable_args_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5fargs_5ffrom
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_translatable_args_from.case_1
  have h_ite_v5 := (show if_0_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 v1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5ftranslatable_5fargs_5ffrom
    have hG := Store.Grows.refl s
    rcases Store.boolean_value_native h_a0 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      store_step with ih.eo__24eo_5ftranslatable_5fterm s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_a1 h_v1 v1
      ite_done hinv1 hG with (native_ite_true_rep _ hx_3 h_v3)
    · ite_branch hbv_3
      store_step with Store.native_bool_spec s false hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 dropping h_a0 h_a1 h_v1 v1
      ite_done hinv1 hG with (native_ite_false_rep _ hx_3 h_v4))
  store_step with h_ite_v5 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a1 h_ite_v5 h_v1 v1
  case_again hinv1 hG with h_v5 h_v2 in EoCases.__eo_translatable_args_from.case_1 using

/-- Case 1 of `$eo_translatable_args_from`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_1_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = some (__eo_translatable_args_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_1_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 = case_1_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 from by
    unfold try_1_eo__24eo_5ftranslatable_5fargs_5ffrom case_1_eo__24eo_5ftranslatable_5fargs_5ffrom
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_1_eo__24eo_5ftranslatable_5fargs_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

/-- logos's `__eo_translatable_args_from` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fargs_5ffrom.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_translatable_args_from x_a0 x_a1 =
      (firstSome [EoCases.__eo_translatable_args_from.case_0 x_a0 x_a1, EoCases.__eo_translatable_args_from.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_args_from
  unfold EoCases.__eo_translatable_args_from.case_0 EoCases.__eo_translatable_args_from.case_1
  logos_eq

theorem step_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__eo_translatable_args_from x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __eo_translatable_args_from x_a0 x_a1 = __eo_translatable_args_from y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fargs_5ffrom.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24eo_5ftranslatable_5fargs_5ffrom
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  round_step with try_0_eo__24eo_5ftranslatable_5fargs_5ffrom_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using
  round_step with try_1_eo__24eo_5ftranslatable_5fargs_5ffrom_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hc0
  round_stuck hinv3 hG using hc0 hc1 in EoCases.__eo_translatable_args_from.case_0 EoCases.__eo_translatable_args_from.case_1 splitting x_a0 x_a1

theorem body_eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_args_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24eo_5ftranslatable_5fargs_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_args_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24eo_5ftranslatable_5fargs_5ffrom body_eo__24eo_5ftranslatable_5fargs_5ffrom_loop
  step with step_eo__24eo_5ftranslatable_5fargs_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, hnext, hrep0, hrep1, heq⟩ := hr
      simp only
      have hlen : next.length = 2 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 s1 y0 y1 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1
      unfold body_eo__24eo_5ftranslatable_5fargs_5ffrom at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24eo_5ftranslatable_5fargs_5ffrom_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fargs_5ffrom.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftranslatable_5fargs_5ffrom
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fargs_5ffrom s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_translatable_args_from x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fargs_5ffrom_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fcmd
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fcmd_2eassume_5fpush.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_translatable_cmd.case_0
  store_step with ih.eo__24eo_5ftranslatable_5fterm s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  case_done hinv1 hG with h_v2 in EoCases.__eo_translatable_cmd.case_0 using

/-- Case 0 of `$eo_translatable_cmd`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_0_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5ftranslatable_5fcmd s a0 = case_0_eo__24eo_5ftranslatable_5fcmd s a0 from by
    unfold try_0_eo__24eo_5ftranslatable_5fcmd case_0_eo__24eo_5ftranslatable_5fcmd
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5ftranslatable_5fcmd_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_1_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5fcmd
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fcmd_2estep.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__eo_translatable_cmd.case_1
  store_step with ih.eo__24eo_5ftranslatable_5frule_5fargs s v1 v2 _ _ hinv h64 hrem h_v1 h_v2 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying dropping h_a0 h_v1 h_v2 h_v3 v1 v2 v3
  case_done hinv1 hG with h_v4 in EoCases.__eo_translatable_cmd.case_1 using

/-- Case 1 of `$eo_translatable_cmd`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_1_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_1_eo__24eo_5ftranslatable_5fcmd s a0 = case_1_eo__24eo_5ftranslatable_5fcmd s a0 from by
    unfold try_1_eo__24eo_5ftranslatable_5fcmd case_1_eo__24eo_5ftranslatable_5fcmd
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_1_eo__24eo_5ftranslatable_5fcmd_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_2_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_2_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eo_5ftranslatable_5fcmd
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__eo_translatable_cmd.case_2 using

/-- logos's `__eo_translatable_cmd` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fcmd.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_cmd x_a0 =
      (firstSome [EoCases.__eo_translatable_cmd.case_0 x_a0, EoCases.__eo_translatable_cmd.case_1 x_a0, EoCases.__eo_translatable_cmd.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_cmd
  unfold EoCases.__eo_translatable_cmd.case_0 EoCases.__eo_translatable_cmd.case_1 EoCases.__eo_translatable_cmd.case_2
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fcmd s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_cmd x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fcmd.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fcmd
  have hG := Store.Grows.refl s
  case_step with try_0_eo__24eo_5ftranslatable_5fcmd_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  case_step with try_1_eo__24eo_5ftranslatable_5fcmd_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hc0
  case_step with case_2_eo__24eo_5ftranslatable_5fcmd_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hc0 hc1
  body_stuck hinv3 hG using hc0 hc1 hc2 in EoCases.__eo_translatable_cmd.case_0 EoCases.__eo_translatable_cmd.case_1 EoCases.__eo_translatable_cmd.case_2 splitting x_a0

theorem eo__24eo_5ftranslatable_5fcmd_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fcmd.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fcmd
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fcmd s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_cmd x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fcmd_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fcmd_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fcmd_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_cmd_list.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd_list.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fcmd_5flist
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s1 v0 a0 _ _ hinv1 h64 (hG.rem hrem) h_v0 h_a0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_cmd_list.case_0 using

/-- logos's `__eo_translatable_cmd_list` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fcmd_5flist.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_cmd_list x_a0 =
      (firstSome [EoCases.__eo_translatable_cmd_list.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_cmd_list
  unfold EoCases.__eo_translatable_cmd_list.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fcmd_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fcmd_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_cmd_list x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fcmd_5flist.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fcmd_5flist
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fcmd_5flist_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_cmd_list.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5fcmd_5flist_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fcmd_5flist.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fcmd_5flist
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fcmd_5flist s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_cmd_list x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fcmd_5flist_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = some (__eo_translatable_cmd_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fcmdl_2enil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_cmd_list_from.case_0
  case_done hinv1 hG with h_a0 in EoCases.__eo_translatable_cmd_list_from.case_0 using

/-- Case 0 of `$eo_translatable_cmd_list_from`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = some (__eo_translatable_cmd_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fcmdl_2enil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CCmdList.nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CCmdList, Embed.enc_CCmdList])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_cmd_list_from.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

theorem case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = some (__eo_translatable_cmd_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fcmdl_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_translatable_cmd_list_from.case_1
  have h_ite_v5 := (show if_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 v1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
    have hG := Store.Grows.refl s
    rcases Store.boolean_value_native h_a0 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      store_step with ih.eo__24eo_5ftranslatable_5fcmd s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_a1 h_v1 v1
      ite_done hinv1 hG with (native_ite_true_rep _ hx_3 h_v3)
    · ite_branch hbv_3
      store_step with Store.native_bool_spec s false hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 dropping h_a0 h_a1 h_v1 v1
      ite_done hinv1 hG with (native_ite_false_rep _ hx_3 h_v4))
  store_step with h_ite_v5 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a1 h_ite_v5 h_v1 v1
  case_again hinv1 hG with h_v5 h_v2 in EoCases.__eo_translatable_cmd_list_from.case_1 using

/-- Case 1 of `$eo_translatable_cmd_list_from`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = some (__eo_translatable_cmd_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 = case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 from by
    unfold try_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

/-- logos's `__eo_translatable_cmd_list_from` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_translatable_cmd_list_from x_a0 x_a1 =
      (firstSome [EoCases.__eo_translatable_cmd_list_from.case_0 x_a0 x_a1, EoCases.__eo_translatable_cmd_list_from.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_cmd_list_from
  unfold EoCases.__eo_translatable_cmd_list_from.case_0 EoCases.__eo_translatable_cmd_list_from.case_1
  logos_eq

theorem step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__eo_translatable_cmd_list_from x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __eo_translatable_cmd_list_from x_a0 x_a1 = __eo_translatable_cmd_list_from y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  round_step with try_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using
  round_step with try_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hc0
  round_stuck hinv3 hG using hc0 hc1 in EoCases.__eo_translatable_cmd_list_from.case_0 EoCases.__eo_translatable_cmd_list_from.case_1 splitting x_a0 x_a1

theorem body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_cmd_list_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_cmd_list_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_loop
  step with step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, hnext, hrep0, hrep1, heq⟩ := hr
      simp only
      have hlen : next.length = 2 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 s1 y0 y1 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1
      unfold body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_translatable_cmd_list_from x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_list.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_list.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5flist
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24eo_5ftranslatable_5flist_5ffrom s1 v0 a0 _ _ hinv1 h64 (hG.rem hrem) h_v0 h_a0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_list.case_0 using

/-- logos's `__eo_translatable_list` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5flist.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_list x_a0 =
      (firstSome [EoCases.__eo_translatable_list.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_list
  unfold EoCases.__eo_translatable_list.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_list x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5flist.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5flist
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5flist_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_list.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5flist_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5flist.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5flist
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5flist s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_list x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5flist_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = some (__eo_translatable_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5flist_5ffrom
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_list_from.case_0
  case_done hinv1 hG with h_a0 in EoCases.__eo_translatable_list_from.case_0 using

set_option linter.internalConstructors false in
/-- Case 0 of `$eo_translatable_list_from`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_0_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = some (__eo_translatable_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5ftranslatable_5flist_5ffrom
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_list_from.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

theorem case_1_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = some (__eo_translatable_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5flist_5ffrom
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_translatable_list_from.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_translatable_list_from.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_translatable_list_from.case_1
  have h_ite_v9 := (show if_0_eo__24eo_5ftranslatable_5flist_5ffrom s1 a0 v5 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5ftranslatable_5flist_5ffrom
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_a0 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with ih.eo__24eo_5ftranslatable_5fterm s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_a0 h_v4 h_v5 h_v6 v4 v5 v6
      ite_done hinv2 hG with (native_ite_true_rep _ hx_7 h_v7)
    · ite_branch hbv_7
      store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v8, s2, hinv2, h_v8⟩ growing hG carrying h_v2 dropping h_a0 h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
      ite_done hinv2 hG with (native_ite_false_rep _ hx_7 h_v8))
  store_step with h_ite_v9 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v2 dropping h_ite_v9 h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  case_again hinv2 hG with h_v9 h_v2 in EoCases.__eo_translatable_list_from.case_1 using hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$eo_translatable_list_from`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    try_1_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = some (__eo_translatable_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24eo_5ftranslatable_5flist_5ffrom
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_list_from.case_1
  · simp only [ite_true]
    exact case_1_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1

theorem case_2_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__eo_translatable_list_from.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__eo_translatable_list_from.case_2 x_a0 x_a1 = some (__eo_translatable_list_from y0 y1)
      | core.result.Result.Ok none => EoCases.__eo_translatable_list_from.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eo_5ftranslatable_5flist_5ffrom
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__eo_translatable_list_from.case_2 using

/-- logos's `__eo_translatable_list_from` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5flist_5ffrom.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_translatable_list_from x_a0 x_a1 =
      (firstSome [EoCases.__eo_translatable_list_from.case_0 x_a0 x_a1, EoCases.__eo_translatable_list_from.case_1 x_a0 x_a1, EoCases.__eo_translatable_list_from.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_list_from
  unfold EoCases.__eo_translatable_list_from.case_0 EoCases.__eo_translatable_list_from.case_1 EoCases.__eo_translatable_list_from.case_2
  logos_eq

theorem step_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__eo_translatable_list_from x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __eo_translatable_list_from x_a0 x_a1 = __eo_translatable_list_from y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5flist_5ffrom.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24eo_5ftranslatable_5flist_5ffrom
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  round_step with try_0_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using
  round_step with try_1_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hc0
  round_step with case_2_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hc0 hc1
  round_stuck hinv4 hG using hc0 hc1 hc2 in EoCases.__eo_translatable_list_from.case_0 EoCases.__eo_translatable_list_from.case_1 EoCases.__eo_translatable_list_from.case_2 splitting x_a0 x_a1

theorem body_eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_list_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24eo_5ftranslatable_5flist_5ffrom s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_list_from x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24eo_5ftranslatable_5flist_5ffrom body_eo__24eo_5ftranslatable_5flist_5ffrom_loop
  step with step_eo__24eo_5ftranslatable_5flist_5ffrom_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, hnext, hrep0, hrep1, heq⟩ := hr
      simp only
      have hlen : next.length = 2 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 s1 y0 y1 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1
      unfold body_eo__24eo_5ftranslatable_5flist_5ffrom at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24eo_5ftranslatable_5flist_5ffrom_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5flist_5ffrom.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftranslatable_5flist_5ffrom
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 793#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24eo_5ftranslatable_5flist_5ffrom s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_translatable_list_from x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_793 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_793 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5flist_5ffrom_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fproof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24eo_5ftranslatable_5fproof s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_proof.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_proof.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fproof
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftranslatable_5fargs s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0
  have h_ite_v3 := (show if_0_eo__24eo_5ftranslatable_5fproof s1 v0 a1 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5ftranslatable_5fproof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      store_step with ih.eo__24eo_5ftranslatable_5fcmd_5flist s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 v0
      ite_done hinv2 hG with (native_ite_true_rep _ hx_1 h_v1)
    · ite_branch hbv_1
      store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying dropping h_v0 hinv1 s1 v0
      ite_done hinv2 hG with (native_ite_false_rep _ hx_1 h_v2))
  store_step with h_ite_v3 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_ite_v3 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v3 in EoCases.__eo_translatable_proof.case_0 using

/-- logos's `__eo_translatable_proof` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fproof.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_translatable_proof x_a0 x_a1 =
      (firstSome [EoCases.__eo_translatable_proof.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_proof
  unfold EoCases.__eo_translatable_proof.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fproof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftranslatable_5fproof s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_proof x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fproof.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5ftranslatable_5fproof
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fproof_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_proof.case_0 splitting x_a0 x_a1

theorem eo__24eo_5ftranslatable_5fproof_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fproof.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftranslatable_5fproof
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fproof s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_translatable_proof x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fproof_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
