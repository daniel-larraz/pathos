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

theorem case_0_eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_from_int_eval_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_from_int_eval_rec.case_0 x_a0 x_a1 x_a2 = some (__str_from_int_eval_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_from_int_eval_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5ffrom_5fint_5feval_5frec
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s 0#u32 (0) (by rfl) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__str_from_int_eval_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 dropping h_a1 h_v0 hinv1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_eq s2 e_v2 (by rw [he_v2]; rfl) h_a2 h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a2 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  have h_ite_v4 := (show if_0_eo__24str_5ffrom_5fint_5feval_5frec s3 v2 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5ffrom_5fint_5feval_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v2 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      step as ⟨e_v3, he_v3⟩
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a2 dropping h_v2 v2
      replace h_v3 := Represents.rep_of_eq h_v3 (y := Eo.Term.String (SmtEval.native_string_lit "0")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v3]; decide)
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_3 h_v3)
    · ite_branch hbv_3
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_3 h_a2)
    · ite_branch hbv_3
      ite_stuck hinv3 hG with hx_3)
  store_step with h_ite_v4 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying dropping h_a2 h_ite_v4 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v4 in EoCases.__str_from_int_eval_rec.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = some (__str_from_int_eval_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5ffrom_5fint_5feval_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_from_int_eval_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_from_int_eval_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_from_int_eval_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 10#u32 (10) (by rfl) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_int_div s2 e_v8 (by rw [he_v8]; rfl) h_a1 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 48#u32 (48) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 dropping hinv3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 10#u32 (10) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 h_v9 dropping hinv4 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_int_mod s5 e_v11 (by rw [he_v11]; rfl) h_a1 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a2 h_v2 h_v8 h_v9 dropping h_a1 h_v10 he_v11 hinv5 e_v11 s5 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v11 h_v9 he_v12 hinv6 e_v12 s6 v11 v9
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_to_str s7 e_v13 (by rw [he_v13]; rfl) h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v12 he_v13 hinv7 e_v13 s7 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_concat s8 e_v14 (by rw [he_v14]; rfl) h_v13 h_a2 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v8 dropping h_a2 h_v13 he_v14 hinv8 e_v14 s8 v13
  case_again hinv9 hG with h_v2 h_v8 h_v14 in EoCases.__str_from_int_eval_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$str_from_int_eval_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = some (__str_from_int_eval_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5ffrom_5fint_5feval_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40TypedList_2econs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_from_int_eval_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5ffrom_5fint_5feval_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

/-- logos's `__str_from_int_eval_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5ffrom_5fint_5feval_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_from_int_eval_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_from_int_eval_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_from_int_eval_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_from_int_eval_rec
  unfold EoCases.__str_from_int_eval_rec.case_0 EoCases.__str_from_int_eval_rec.case_1
  logos_eq

theorem step_eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_from_int_eval_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __str_from_int_eval_rec x_a0 x_a1 x_a2 = __str_from_int_eval_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5ffrom_5fint_5feval_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24str_5ffrom_5fint_5feval_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with case_0_eo__24str_5ffrom_5fint_5feval_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with try_1_eo__24str_5ffrom_5fint_5feval_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_from_int_eval_rec.case_0 EoCases.__str_from_int_eval_rec.case_1

theorem body_eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_from_int_eval_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24str_5ffrom_5fint_5feval_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_from_int_eval_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24str_5ffrom_5fint_5feval_5frec body_eo__24str_5ffrom_5fint_5feval_5frec_loop
  step with step_eo__24str_5ffrom_5fint_5feval_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24str_5ffrom_5fint_5feval_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5ffrom_5fint_5feval_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5ffrom_5fint_5feval_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5ffrom_5fint_5feval_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1093#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5ffrom_5fint_5feval_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_from_int_eval_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1093 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1093 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5ffrom_5fint_5feval_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_compatible.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_compatible.case_0 x_a0 x_a1 = some (__str_is_compatible y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_compatible.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fis_5fcompatible
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_compatible.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_compatible.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_is_compatible.case_0
  pat_same v12 v5 with h_v12 h_v5 using hinv2 else hinv2 hG in EoCases.__str_is_compatible.case_0
  case_again hinv2 hG with h_v2 h_v9 in EoCases.__str_is_compatible.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 0 of `$str_is_compatible`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_compatible.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_compatible.case_0 x_a0 x_a1 = some (__str_is_compatible y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_compatible.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fis_5fcompatible
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_compatible.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fis_5fcompatible_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_compatible.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_compatible.case_1 x_a0 x_a1 = some (__str_is_compatible y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_compatible.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fis_5fcompatible
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_compatible.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_compatible.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_is_compatible.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v5 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 h_v9 hinv1 s1 v4 v6 v8 v9
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_is_compatible.case_1
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_eq s2 e_v14 (by rw [he_v14]; rfl) h_v5 h_v12 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  have h_ite_v18 := (show if_0_eo__24str_5fis_5fcompatible s3 v14 v5 v12 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fis_5fcompatible
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
    · ite_branch hbv_15
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v5 h_v12 dropping h_v14 v14
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_15 h_v15)
    · ite_branch hbv_15
      store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying h_v5 h_v12 dropping h_v14 v14
      store_step with ih.eo__24are_5fdistinct_5fterms_5ftype s4 v5 v12 v16 _ _ _ hinv4 h64 (hG.rem hrem) h_v5 h_v12 h_v16 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying dropping h_v12 h_v16 h_v5 v12 v16 v5
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_15 h_v17)
    · ite_branch hbv_15
      ite_stuck hinv3 hG with hx_15)
  store_step with h_ite_v18 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v12 h_v14 h_v5 hinv3 s3 v12 v14 v5
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v18 dropping hinv4 s4
  have h_req_v21 := (show requires_1_eo__24str_5fis_5fcompatible s5 v18 v19 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24str_5fis_5fcompatible
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v18 v19 with h_v18 h_v19 using hinv5 hG
    req_stuck h_v18 as hq_v18 using hinv5 hG
    store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v18 h_v19 hinv5 s5 v18 v19
    req_done hinv6 hG with h_v20 using hq_v18)
  store_step with h_req_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying dropping h_req_v21 h_v18 h_v19 hinv5 s5 v18 v19
  case_done hinv7 hG with h_v21 in EoCases.__str_is_compatible.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 1 of `$str_is_compatible`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_compatible.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_compatible.case_1 x_a0 x_a1 = some (__str_is_compatible y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_compatible.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fis_5fcompatible
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_compatible.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fis_5fcompatible_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_compatible.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_compatible.case_2 x_a0 x_a1 = some (__str_is_compatible y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_compatible.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fis_5fcompatible
  have hG := Store.Grows.refl s
  store_step with ih.eo__24str_5fis_5fempty s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0
  store_step with ih.eo__24str_5fis_5fempty s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_v0 dropping h_a1 hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_or s2 e_v2 (by rw [he_v2]; rfl) h_v0 h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v0 h_v1 he_v2 hinv2 e_v2 s2 v0 v1
  case_done hinv3 hG with h_v2 in EoCases.__str_is_compatible.case_2 using hn_a0 hn_a1

/-- logos's fall-through helpers of `__str_is_compatible`, each the program's cases from its first on. -/
theorem eo__24str_5fis_5fcompatible.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___str_is_compatible x_a0 x_a1 =
      firstSome [EoCases.__str_is_compatible.case_1 x_a0 x_a1, EoCases.__str_is_compatible.case_2 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___str_is_compatible
  unfold EoCases.__str_is_compatible.case_1 EoCases.__str_is_compatible.case_2
  logos_eq_deep

/-- logos's `__str_is_compatible` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fis_5fcompatible.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_is_compatible x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_is_compatible.case_0 x_a0 x_a1, EoCases.__str_is_compatible.case_1 x_a0 x_a1, EoCases.__str_is_compatible.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_is_compatible
  unfold EoCases.__str_is_compatible.case_0
  have hn := eo__24str_5fis_5fcompatible.helper_1
  logos_eq_deep

theorem step_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_is_compatible x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __str_is_compatible x_a0 x_a1 = __str_is_compatible y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fis_5fcompatible.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24str_5fis_5fcompatible
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with try_0_eo__24str_5fis_5fcompatible_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with try_1_eo__24str_5fis_5fcompatible_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_step with case_2_eo__24str_5fis_5fcompatible_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__str_is_compatible.case_0 EoCases.__str_is_compatible.case_1 EoCases.__str_is_compatible.case_2

theorem body_eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_compatible x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24str_5fis_5fcompatible s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_compatible x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24str_5fis_5fcompatible body_eo__24str_5fis_5fcompatible_loop
  step with step_eo__24str_5fis_5fcompatible_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24str_5fis_5fcompatible at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fis_5fcompatible_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fis_5fcompatible.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fis_5fcompatible
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1094#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fis_5fcompatible s1 a0 a1) (fun s' t => Represents.rep s' t (__str_is_compatible x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1094 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1094 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fis_5fcompatible_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fis_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fis_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_empty.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_empty.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fis_5fempty
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__str_is_empty.case_0
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__str_is_empty.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__str_is_empty.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv1 s1 v3 v5
  case_done hinv2 hG with h_v6 in EoCases.__str_is_empty.case_0 using hn_a0 hn_v1 hn_v3 hn_v4

/-- Case 0 of `$str_is_empty`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fis_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fis_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_empty.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_empty.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24str_5fis_5fempty s a0 = case_0_eo__24str_5fis_5fempty s a0 from by
    unfold try_0_eo__24str_5fis_5fempty case_0_eo__24str_5fis_5fempty
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24str_5fis_5fempty_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24str_5fis_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fis_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_empty.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_empty.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fis_5fempty
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_is_empty.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_is_empty.case_1 using hn_a0

theorem case_2_eo__24str_5fis_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fis_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_empty.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_empty.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fis_5fempty
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_is_empty.case_2 using hn_a0

/-- logos's `__str_is_empty` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fis_5fempty.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_is_empty x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_is_empty.case_0 x_a0, EoCases.__str_is_empty.case_1 x_a0, EoCases.__str_is_empty.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_is_empty
  unfold EoCases.__str_is_empty.case_0 EoCases.__str_is_empty.case_1 EoCases.__str_is_empty.case_2
  logos_eq

theorem body_eo__24str_5fis_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fis_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_empty x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fis_5fempty.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fis_5fempty
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24str_5fis_5fempty_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24str_5fis_5fempty_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with case_2_eo__24str_5fis_5fempty_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hc0 hc1 hc2 in EoCases.__str_is_empty.case_0 EoCases.__str_is_empty.case_1 EoCases.__str_is_empty.case_2

theorem eo__24str_5fis_5fempty_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fis_5fempty.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fis_5fempty
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fis_5fempty s1 a0) (fun s' t => Represents.rep s' t (__str_is_empty x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fis_5fempty_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = some (__str_is_multiset_subset_strict y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_multiset_subset_strict.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_multiset_subset_strict.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_multiset_subset_strict.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_erase n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_a1 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_erase n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_a1 h_v5 hinv4 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_eq s5 e_v11 (by rw [he_v11]; rfl) h_a1 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a2 h_v2 h_v5 h_v8 dropping h_a1 h_v10 he_v11 hinv5 e_v11 s5 v10
  have h_ite_v15 := (show if_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s6 v11 v5 a2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a2 h_v2 h_v5 h_v8 dropping h_v11 v11
      store_step with Store.apply_rep s7 v12 v5 _ _ hinv7 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v12 h_v5 v12 v5
      store_step with Store.apply_rep s8 v13 a2 _ _ hinv8 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v13 hinv8 s8 v13
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_12 h_v14)
    · ite_branch hbv_12
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_12 h_a2)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v15 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v8 dropping h_ite_v15 h_v11 h_v5 hinv6 s6 v11 v5
  case_again hinv7 hG with h_v2 h_v8 h_v15 in EoCases.__str_is_multiset_subset_strict.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_is_multiset_subset_strict`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = some (__str_is_multiset_subset_strict y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_multiset_subset_strict.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_is_multiset_subset_strict.case_1 x_a0 x_a1 x_a2 = some (__str_is_multiset_subset_strict y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
  have hG := Store.Grows.refl s
  store_step with ih.eo__24str_5fis_5fempty s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  have h_ite_v12 := (show if_2_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s1 v0 a1 a2 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      store_step with ih.eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s1 a1 a2 _ _ hinv1 h64 (hG.rem hrem) h_a1 h_a2 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 v0
      ite_done hinv2 hG with (eo_ite_true_rep _ hx_1 h_v1)
    · ite_branch hbv_1
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 v0
      step as ⟨e_v3, he_v3⟩
      store_step with Store.builtin_spec_list_erase n ih.eo__24eo_5fis_5flist_5fnil s2 e_v3 (by rw [he_v3]; rfl) h_v2 h_a1 h_a0 hinv2 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v3, s3, hinv3, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v2 he_v3 e_v3 v2
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s3 hinv3 h64 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v3 dropping hinv3 s3
      step as ⟨e_v5, he_v5⟩
      store_step with Store.builtin_spec_list_erase n ih.eo__24eo_5fis_5flist_5fnil s4 e_v5 (by rw [he_v5]; rfl) h_v4 h_a1 h_a0 hinv4 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v3 dropping h_v4 he_v5 hinv4 e_v5 s4 v4
      step as ⟨e_v6, he_v6⟩
      store_step with Store.builtin_spec_eq s5 e_v6 (by rw [he_v6]; rfl) h_a1 h_v5 hinv5 h64 as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying h_a0 h_a2 h_v3 dropping h_a1 h_v5 he_v6 hinv5 e_v6 s5 v5
      have h_ite_v10 := (show if_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s6 v6 a0 a2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
        · ite_branch hbv_7
          store_step with CtorSpec.eo__40_40TypedList_2econs.constant s6 hinv6 h64 as ⟨v7, s7, hinv7, h_v7⟩ growing hG carrying h_a0 h_a2 h_v3 dropping h_v6 v6
          store_step with Store.apply_rep s7 v7 a0 _ _ hinv7 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s8, hinv8, h_v8⟩ growing hG carrying h_a2 h_v3 dropping h_a0 h_v7 v7
          store_step with Store.apply_rep s8 v8 a2 _ _ hinv8 h64 h_v8 h_a2 (by ns_tac) (by ns_tac) as ⟨v9, s9, hinv9, h_v9⟩ growing hG carrying h_a2 h_v3 dropping h_v8 v8
          ite_done hinv9 hG with (eo_ite_true_rep _ hx_7 h_v9)
        · ite_branch hbv_7
          ite_done hinv6 hG with (eo_ite_false_rep _ hx_7 h_a2)
        · ite_branch hbv_7
          ite_stuck hinv6 hG with hx_7)
      store_step with h_ite_v10 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v3 dropping h_a0 h_ite_v10 h_v6 hinv6 s6 v6
      store_step with ih.eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s7 v3 v10 _ _ hinv7 h64 (hG.rem hrem) h_v3 h_v10 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying dropping h_v10 h_v3 hinv7 s7 v10 v3
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_1 h_v11)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v12 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying dropping h_a0 h_ite_v12 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v12 in EoCases.__str_is_multiset_subset_strict.case_1 using hn_a0 hn_a1 hn_a2

/-- logos's `__str_is_multiset_subset_strict` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fis_5fmultiset_5fsubset_5fstrict.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_is_multiset_subset_strict x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_is_multiset_subset_strict.case_0 x_a0 x_a1 x_a2, EoCases.__str_is_multiset_subset_strict.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_is_multiset_subset_strict
  unfold EoCases.__str_is_multiset_subset_strict.case_0 EoCases.__str_is_multiset_subset_strict.case_1
  logos_eq

theorem step_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_is_multiset_subset_strict x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __str_is_multiset_subset_strict x_a0 x_a1 x_a2 = __str_is_multiset_subset_strict y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fis_5fmultiset_5fsubset_5fstrict.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24str_5fis_5fmultiset_5fsubset_5fstrict
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_is_multiset_subset_strict.case_0 EoCases.__str_is_multiset_subset_strict.case_1

theorem body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_multiset_subset_strict x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_multiset_subset_strict x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_loop
  step with step_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fis_5fmultiset_5fsubset_5fstrict.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fis_5fmultiset_5fsubset_5fstrict
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1096#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_is_multiset_subset_strict x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1096 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1096 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict_done.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict_done.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_multiset_subset_strict_done.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_multiset_subset_strict_done.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_multiset_subset_strict_done.case_0
  store_step with ih.eo__24str_5fvalue_5flen s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with ih.eo__24are_5fdistinct_5fterms_5flist_5frec s5 v5 a0 v10 _ _ _ hinv5 h64 (hG.rem hrem) h_v5 h_a0 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_and s6 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v2 dropping h_v11 h_v9 he_v12 hinv6 e_v12 s6 v11 v9
  have h_ite_v15 := (show if_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s7 v12 a0 v2 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v2 dropping h_v12 v12
      ite_done hinv8 hG with (eo_ite_true_rep _ hx_13 h_v13)
    · ite_branch hbv_13
      store_step with ih.eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s7 a0 v2 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying dropping h_a0 h_v12 h_v2 v12 v2
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_13 h_v14)
    · ite_branch hbv_13
      ite_stuck hinv7 hG with hx_13)
  store_step with h_ite_v15 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying dropping h_a0 h_ite_v15 h_v12 h_v2 hinv7 s7 v12 v2
  case_done hinv8 hG with h_v15 in EoCases.__str_is_multiset_subset_strict_done.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 0 of `$str_is_multiset_subset_strict_done`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict_done.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict_done.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__40_40TypedList_2econs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_multiset_subset_strict_done.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_is_multiset_subset_strict_done.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_is_multiset_subset_strict_done.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_is_multiset_subset_strict_done.case_1 using hn_a0 hn_a1

/-- logos's `__str_is_multiset_subset_strict_done` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_is_multiset_subset_strict_done x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_is_multiset_subset_strict_done.case_0 x_a0 x_a1, EoCases.__str_is_multiset_subset_strict_done.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_is_multiset_subset_strict_done
  unfold EoCases.__str_is_multiset_subset_strict_done.case_0 EoCases.__str_is_multiset_subset_strict_done.case_1
  logos_eq

theorem body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_multiset_subset_strict_done x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_is_multiset_subset_strict_done.case_0 EoCases.__str_is_multiset_subset_strict_done.case_1

theorem eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1097#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone s1 a0 a1) (fun s' t => Represents.rep s' t (__str_is_multiset_subset_strict_done x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1097 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1097 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_5fdone_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_0 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fis_5fprefix_5fflat
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_is_prefix_flat.case_0 using hn_a0 hn_a1

theorem case_1_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fis_5fprefix_5fflat
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_prefix_flat.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_prefix_flat.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_is_prefix_flat.case_1
  pat_same v12 v5 with h_v12 h_v5 using hinv2 else hinv2 hG in EoCases.__str_is_prefix_flat.case_1
  case_again hinv2 hG with h_v2 h_v9 in EoCases.__str_is_prefix_flat.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 1 of `$str_is_prefix_flat`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fis_5fprefix_5fflat
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_prefix_flat.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fis_5fprefix_5fflat_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fis_5fprefix_5fflat
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_is_prefix_flat.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_is_prefix_flat.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_2
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_is_prefix_flat.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v11 dropping h_a1 h_v12 h_v4 h_v6 h_v8 h_v9 hinv1 s1 v12 v4 v6 v8 v9
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_is_prefix_flat.case_2
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying dropping h_v11 h_v13 hinv2 s2 v11 v13
  case_done hinv3 hG with h_v14 in EoCases.__str_is_prefix_flat.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 2 of `$str_is_prefix_flat`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fis_5fprefix_5fflat
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_is_prefix_flat.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fis_5fprefix_5fflat_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_is_prefix_flat.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_is_prefix_flat.case_3 x_a0 x_a1 = some (__str_is_prefix_flat y0 y1)
      | core.result.Result.Ok none => EoCases.__str_is_prefix_flat.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fis_5fprefix_5fflat
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_is_prefix_flat.case_3 using hn_a0 hn_a1

/-- logos's fall-through helpers of `__str_is_prefix_flat`, each the program's cases from its first on. -/
theorem eo__24str_5fis_5fprefix_5fflat.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___str_is_prefix_flat x_a0 x_a1 =
      firstSome [EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1, EoCases.__str_is_prefix_flat.case_3 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___str_is_prefix_flat
  unfold EoCases.__str_is_prefix_flat.case_2 EoCases.__str_is_prefix_flat.case_3
  logos_eq_deep

/-- logos's `__str_is_prefix_flat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fis_5fprefix_5fflat.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_is_prefix_flat x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_is_prefix_flat.case_0 x_a0 x_a1, EoCases.__str_is_prefix_flat.case_1 x_a0 x_a1, EoCases.__str_is_prefix_flat.case_2 x_a0 x_a1, EoCases.__str_is_prefix_flat.case_3 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_is_prefix_flat
  unfold EoCases.__str_is_prefix_flat.case_0 EoCases.__str_is_prefix_flat.case_1
  have hn := eo__24str_5fis_5fprefix_5fflat.helper_1
  logos_eq_deep

theorem step_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_is_prefix_flat x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __str_is_prefix_flat x_a0 x_a1 = __str_is_prefix_flat y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fis_5fprefix_5fflat.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24str_5fis_5fprefix_5fflat
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24str_5fis_5fprefix_5fflat_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with try_1_eo__24str_5fis_5fprefix_5fflat_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_step with try_2_eo__24str_5fis_5fprefix_5fflat_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1
  round_step with case_3_eo__24str_5fis_5fprefix_5fflat_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1 hc2
  round_stuck hinv5 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 in EoCases.__str_is_prefix_flat.case_0 EoCases.__str_is_prefix_flat.case_1 EoCases.__str_is_prefix_flat.case_2 EoCases.__str_is_prefix_flat.case_3

theorem body_eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_prefix_flat x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24str_5fis_5fprefix_5fflat s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_is_prefix_flat x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24str_5fis_5fprefix_5fflat body_eo__24str_5fis_5fprefix_5fflat_loop
  step with step_eo__24str_5fis_5fprefix_5fflat_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24str_5fis_5fprefix_5fflat at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fis_5fprefix_5fflat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fis_5fprefix_5fflat.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fis_5fprefix_5fflat
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1098#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fis_5fprefix_5fflat s1 a0 a1) (fun s' t => Represents.rep s' t (__str_is_prefix_flat x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1098 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1098 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fis_5fprefix_5fflat_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fleq_5feval_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_leq_eval_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_leq_eval_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fleq_5feval_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_leq_eval_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_leq_eval_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_leq_eval_rec.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_leq_eval_rec.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_leq_eval_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_leq_eval_rec.case_0
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_eq s2 e_v14 (by rw [he_v14]; rfl) h_v5 h_v12 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  have h_ite_v19 := (show if_0_eo__24str_5fleq_5feval_5frec s3 v14 v2 v9 v12 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fleq_5feval_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
    · ite_branch hbv_15
      store_step with ih.eo__24str_5fleq_5feval_5frec s3 v2 v9 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v9 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v5 h_v12 dropping h_v14 h_v2 h_v9 v14 v2 v9
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_15 h_v15)
    · ite_branch hbv_15
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_to_z s3 e_v16 (by rw [he_v16]; rfl) h_v12 hinv3 h64 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying h_v5 dropping h_v12 h_v14 h_v2 h_v9 he_v16 e_v16 v12 v14 v2 v9
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_to_z s4 e_v17 (by rw [he_v17]; rfl) h_v5 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v16 dropping h_v5 he_v17 e_v17 v5
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_gt s5 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying dropping h_v16 h_v17 he_v18 hinv5 e_v18 s5 v16 v17
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_15 h_v18)
    · ite_branch hbv_15
      ite_stuck hinv3 hG with hx_15)
  store_step with h_ite_v19 as ⟨v19, s4, hinv4, h_v19⟩ growing hG carrying dropping h_ite_v19 h_v12 h_v14 h_v2 h_v5 h_v9 hinv3 s3 v12 v14 v2 v5 v9
  case_done hinv4 hG with h_v19 in EoCases.__str_leq_eval_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 0 of `$str_leq_eval_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fleq_5feval_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_leq_eval_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_leq_eval_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fleq_5feval_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_leq_eval_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fleq_5feval_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fleq_5feval_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_leq_eval_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_leq_eval_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fleq_5feval_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_leq_eval_rec.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_leq_eval_rec.case_1 using hn_a0 hn_a1

theorem case_2_eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fleq_5feval_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_leq_eval_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_leq_eval_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fleq_5feval_5frec
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_leq_eval_rec.case_2 using hn_a0 hn_a1

/-- logos's `__str_leq_eval_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fleq_5feval_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_leq_eval_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_leq_eval_rec.case_0 x_a0 x_a1, EoCases.__str_leq_eval_rec.case_1 x_a0 x_a1, EoCases.__str_leq_eval_rec.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_leq_eval_rec
  unfold EoCases.__str_leq_eval_rec.case_0 EoCases.__str_leq_eval_rec.case_1 EoCases.__str_leq_eval_rec.case_2
  logos_eq

theorem body_eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fleq_5feval_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_leq_eval_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fleq_5feval_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fleq_5feval_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fleq_5feval_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fleq_5feval_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with case_2_eo__24str_5fleq_5feval_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__str_leq_eval_rec.case_0 EoCases.__str_leq_eval_rec.case_1 EoCases.__str_leq_eval_rec.case_2

theorem eo__24str_5fleq_5feval_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fleq_5feval_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fleq_5feval_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1099#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fleq_5feval_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_leq_eval_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1099 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1099 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fleq_5feval_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmembership_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmembership_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_membership_re.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_membership_re.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmembership_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_membership_re.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_membership_re.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_membership_re.case_0
  case_done hinv1 hG with h_v2 in EoCases.__str_membership_re.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_membership_re`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmembership_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmembership_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_membership_re.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_membership_re.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmembership_5fre
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2ein_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_in_re) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_membership_re.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmembership_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__str_membership_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmembership_5fre.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_membership_re x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_membership_re.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_membership_re
  unfold EoCases.__str_membership_re.case_0
  logos_eq

theorem body_eo__24str_5fmembership_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fmembership_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_membership_re x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmembership_5fre.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fmembership_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24str_5fmembership_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__str_membership_re.case_0

theorem eo__24str_5fmembership_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmembership_5fre.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fmembership_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fmembership_5fre s1 a0) (fun s' t => Represents.rep s' t (__str_membership_re x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmembership_5fre_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmembership_5fstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmembership_5fstr s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_membership_str.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_membership_str.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmembership_5fstr
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_membership_str.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_membership_str.case_0
  store_step with CtorSpec.eo_str_2ein_5fre.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_membership_str.case_0
  case_done hinv1 hG with h_v5 in EoCases.__str_membership_str.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_membership_str`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmembership_5fstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmembership_5fstr s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_membership_str.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_membership_str.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmembership_5fstr
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2ein_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_in_re) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_membership_str.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmembership_5fstr_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__str_membership_str` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmembership_5fstr.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_membership_str x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_membership_str.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_membership_str
  unfold EoCases.__str_membership_str.case_0
  logos_eq

theorem body_eo__24str_5fmembership_5fstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fmembership_5fstr s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_membership_str x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmembership_5fstr.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fmembership_5fstr
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24str_5fmembership_5fstr_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__str_membership_str.case_0

theorem eo__24str_5fmembership_5fstr_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmembership_5fstr.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fmembership_5fstr
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fmembership_5fstr s1 a0) (fun s' t => Represents.rep s' t (__str_membership_str x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmembership_5fstr_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmk_5fext_5fdeq s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_ext_deq.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_ext_deq.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmk_5fext_5fdeq
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_ext_deq.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_mk_ext_deq.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__str_mk_ext_deq.case_0
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v5 dropping hinv3 s3
  store_step with CtorSpec.eo_str_2esubstr.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v5 h_v6 dropping hinv4 s4
  store_step with Store.apply_rep s5 v7 a0 _ _ hinv5 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a1 h_a2 h_v5 h_v6 dropping h_a0 h_v7 hinv5 s5 v7
  store_step with Store.apply_rep s6 v8 a2 _ _ hinv6 h64 h_v8 h_a2 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a1 h_a2 h_v5 h_v6 dropping h_v8 hinv6 s6 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by rfl) hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a1 h_a2 h_v5 h_v6 h_v9 dropping hinv7 s7
  store_step with Store.apply_rep s8 v9 v10 _ _ hinv8 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a1 h_a2 h_v5 h_v6 dropping h_v10 h_v9 hinv8 s8 v10 v9
  store_step with Store.apply_rep s9 v6 v11 _ _ hinv9 h64 h_v6 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a1 h_a2 h_v5 dropping h_v11 h_v6 hinv9 s9 v11 v6
  store_step with CtorSpec.eo_str_2esubstr.constant s10 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a1 h_a2 h_v5 h_v12 dropping hinv10 s10
  store_step with Store.apply_rep s11 v13 a1 _ _ hinv11 h64 h_v13 h_a1 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a2 h_v5 h_v12 dropping h_a1 h_v13 hinv11 s11 v13
  store_step with Store.apply_rep s12 v14 a2 _ _ hinv12 h64 h_v14 h_a2 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v5 h_v12 dropping h_a2 h_v14 hinv12 s12 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 1#u32 (1) (by rfl) hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v5 h_v12 h_v15 dropping hinv13 s13
  store_step with Store.apply_rep s14 v15 v16 _ _ hinv14 h64 h_v15 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v5 h_v12 dropping h_v15 h_v16 hinv14 s14 v15 v16
  store_step with Store.apply_rep s15 v12 v17 _ _ hinv15 h64 h_v12 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v5 dropping h_v12 h_v17 hinv15 s15 v12 v17
  store_step with Store.apply_rep s16 v5 v18 _ _ hinv16 h64 h_v5 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying dropping h_v18 h_v5 hinv16 s16 v18 v5
  case_done hinv17 hG with h_v19 in EoCases.__str_mk_ext_deq.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2

/-- Case 0 of `$str_mk_ext_deq`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmk_5fext_5fdeq s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_ext_deq.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_ext_deq.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmk_5fext_5fdeq
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_ext_deq.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmk_5fext_5fdeq_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3

theorem case_1_eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmk_5fext_5fdeq s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_ext_deq.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_ext_deq.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmk_5fext_5fdeq
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_ext_deq.case_1
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_a3 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_mk_ext_deq.case_1
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_seq_2enth.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 a0 _ _ hinv4 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a1 h_a2 h_v4 h_v5 dropping h_a0 h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v7 a2 _ _ hinv5 h64 h_v7 h_a2 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a1 h_a2 h_v4 h_v5 dropping h_v7 hinv5 s5 v7
  store_step with Store.apply_rep s6 v5 v8 _ _ hinv6 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a1 h_a2 h_v4 dropping h_v5 h_v8 hinv6 s6 v5 v8
  store_step with CtorSpec.eo_seq_2enth.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a1 h_a2 h_v4 h_v9 dropping hinv7 s7
  store_step with Store.apply_rep s8 v10 a1 _ _ hinv8 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a2 h_v4 h_v9 dropping h_a1 h_v10 hinv8 s8 v10
  store_step with Store.apply_rep s9 v11 a2 _ _ hinv9 h64 h_v11 h_a2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v4 h_v9 dropping h_a2 h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v9 v12 _ _ hinv10 h64 h_v9 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v4 dropping h_v12 h_v9 hinv10 s10 v12 v9
  store_step with Store.apply_rep s11 v4 v13 _ _ hinv11 h64 h_v4 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying dropping h_v13 h_v4 hinv11 s11 v13 v4
  case_done hinv12 hG with h_v14 in EoCases.__str_mk_ext_deq.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2

/-- Case 1 of `$str_mk_ext_deq`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fmk_5fext_5fdeq s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_ext_deq.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_ext_deq.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fmk_5fext_5fdeq
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_ext_deq.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fmk_5fext_5fdeq_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__str_mk_ext_deq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmk_5fext_5fdeq.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __str_mk_ext_deq x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_mk_ext_deq.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__str_mk_ext_deq.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __str_mk_ext_deq
  unfold EoCases.__str_mk_ext_deq.case_0 EoCases.__str_mk_ext_deq.case_1
  logos_eq

theorem body_eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24str_5fmk_5fext_5fdeq s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_ext_deq x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmk_5fext_5fdeq.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24str_5fmk_5fext_5fdeq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24str_5fmk_5fext_5fdeq_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  case_step with try_1_eo__24str_5fmk_5fext_5fdeq_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 in EoCases.__str_mk_ext_deq.case_0 EoCases.__str_mk_ext_deq.case_1

theorem eo__24str_5fmk_5fext_5fdeq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmk_5fext_5fdeq.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24str_5fmk_5fext_5fdeq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fmk_5fext_5fdeq s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__str_mk_ext_deq x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmk_5fext_5fdeq_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmk_5fre_5floop_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_re_loop_elim_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_re_loop_elim_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmk_5fre_5floop_5felim_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_re_loop_elim_rec.case_0
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_mk_re_loop_elim_rec.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__str_mk_re_loop_elim_rec.case_0
  store_step with CtorSpec.eo_re_2eunion.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a2 dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a2 h_v5 dropping hinv3 s3
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s4 e_v7 (by rw [he_v7]; rfl) h_v6 h_a2 hinv4 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v5 dropping h_a2 h_v6 he_v7 hinv4 e_v7 s4 v6
  store_step with Store.apply_mk_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_re_2enone.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v8 dropping hinv6 s6
  store_step with Store.apply_mk_rep s7 v8 v9 _ _ hinv7 h64 h_v8 h_v9 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv7 s7 v8 v9
  case_done hinv8 hG with h_v10 in EoCases.__str_mk_re_loop_elim_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 0 of `$str_mk_re_loop_elim_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmk_5fre_5floop_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_re_loop_elim_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_re_loop_elim_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmk_5fre_5floop_5felim_5frec
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40_40TypedList_2enil as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_nil) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_re_loop_elim_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmk_5fre_5floop_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_re_loop_elim_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_re_loop_elim_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmk_5fre_5floop_5felim_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_re_loop_elim_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_mk_re_loop_elim_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_mk_re_loop_elim_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__str_mk_re_loop_elim_rec.case_1
  store_step with CtorSpec.eo_re_2eunion.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_a2 hinv4 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with Store.apply_mk_rep s5 v8 v10 _ _ hinv5 h64 h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v10 h_v8 hinv5 s5 v10 v8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v12 a1 _ _ hinv7 h64 h_v12 h_a1 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 h_v11 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_rep s8 v13 a2 _ _ hinv8 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_v2 h_v11 dropping h_a2 h_v13 hinv8 s8 v13
  store_step with ih.eo__24str_5fmk_5fre_5floop_5felim_5frec s9 v2 a1 v14 _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_a1 h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 dropping h_a1 h_v14 h_v2 hinv9 s9 v14 v2
  store_step with Store.apply_mk_rep s10 v11 v15 _ _ hinv10 h64 h_v11 h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v11 h_v15 hinv10 s10 v11 v15
  case_done hinv11 hG with h_v16 in EoCases.__str_mk_re_loop_elim_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$str_mk_re_loop_elim_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fmk_5fre_5floop_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_re_loop_elim_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_re_loop_elim_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fmk_5fre_5floop_5felim_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40TypedList_2econs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_re_loop_elim_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

/-- logos's `__str_mk_re_loop_elim_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmk_5fre_5floop_5felim_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_mk_re_loop_elim_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_mk_re_loop_elim_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_mk_re_loop_elim_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_mk_re_loop_elim_rec
  unfold EoCases.__str_mk_re_loop_elim_rec.case_0 EoCases.__str_mk_re_loop_elim_rec.case_1
  logos_eq

theorem body_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fmk_5fre_5floop_5felim_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_re_loop_elim_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmk_5fre_5floop_5felim_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5fmk_5fre_5floop_5felim_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with try_1_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_mk_re_loop_elim_rec.case_0 EoCases.__str_mk_re_loop_elim_rec.case_1

theorem eo__24str_5fmk_5fre_5floop_5felim_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmk_5fre_5floop_5felim_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fmk_5fre_5floop_5felim_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1103#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fmk_5fre_5floop_5felim_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_mk_re_loop_elim_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1103 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1103 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmk_5fre_5floop_5felim_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_str_in_re_concat_star_char.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_concat_star_char.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_concat_star_char.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_concat_star_char.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_str_2ein_5fre.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v5 h_v8 hinv3 s3 v5 v8
  store_step with Store.apply_rep s4 v9 a1 _ _ hinv4 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v2 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with ih.eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s6 v2 a1 _ _ hinv6 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v11 dropping h_a1 h_v2 hinv6 s6 v2
  store_step with Store.apply_mk_rep s7 v11 v12 _ _ hinv7 h64 h_v11 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v11 h_v12 hinv7 s7 v11 v12
  case_done hinv8 hG with h_v13 in EoCases.__str_mk_str_in_re_concat_star_char.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_mk_str_in_re_concat_star_char`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_str_in_re_concat_star_char.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_concat_star_char.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_concat_star_char.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_mk_str_in_re_concat_star_char.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_concat_star_char.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_concat_star_char.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_mk_str_in_re_concat_star_char.case_1 using hn_a0 hn_a1

/-- logos's `__str_mk_str_in_re_concat_star_char` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_mk_str_in_re_concat_star_char x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_mk_str_in_re_concat_star_char.case_0 x_a0 x_a1, EoCases.__str_mk_str_in_re_concat_star_char.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_mk_str_in_re_concat_star_char
  unfold EoCases.__str_mk_str_in_re_concat_star_char.case_0 EoCases.__str_mk_str_in_re_concat_star_char.case_1
  logos_eq

theorem body_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_str_in_re_concat_star_char x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_mk_str_in_re_concat_star_char.case_0 EoCases.__str_mk_str_in_re_concat_star_char.case_1

theorem eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1104#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar s1 a0 a1) (fun s' t => Represents.rep s' t (__str_mk_str_in_re_concat_star_char x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1104 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1104 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmk_5fstr_5fin_5fre_5fconcat_5fstar_5fchar_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a2 h_a3 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_0
  have h_ite_v15 := (show if_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s2 a3 a0 a2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_a3 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a2 dropping h_a3 h_v2 h_v4 v2 v4
      store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a2 h_v5 dropping
      store_step with Store.apply_rep s4 v6 a0 _ _ hinv4 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_a2 h_v5 dropping h_v6 v6
      store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_a2 dropping h_v5 h_v7 v5 v7
      store_step with Store.apply_rep s6 v8 a2 _ _ hinv6 h64 h_v8 h_a2 (by ns_tac) (by ns_tac) as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_a2 dropping h_v8 v8
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_5 h_v9)
    · ite_branch hbv_5
      store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_a0 h_a2 dropping h_a3 h_v2 h_v4 v2 v4
      store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_a0 h_a2 h_v10 dropping
      store_step with Store.apply_rep s4 v11 a0 _ _ hinv4 h64 h_v11 h_a0 (by ns_tac) (by ns_tac) as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_a2 h_v10 dropping h_a0 h_v11 hinv4 s4 v11
      store_step with Store.apply_rep s5 v10 v12 _ _ hinv5 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_a2 dropping h_v10 h_v12 hinv5 s5 v10 v12
      store_step with Store.apply_rep s6 v13 a2 _ _ hinv6 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying dropping h_a2 h_v13 hinv6 s6 v13
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_5 h_v14)
    · ite_branch hbv_5
      ite_stuck hinv2 hG with hx_5)
  store_step with h_ite_v15 as ⟨v15, s3, hinv3, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v15 in EoCases.__str_mk_str_in_re_sigma_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2

/-- Case 0 of `$str_mk_str_in_re_sigma_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  step with Store.head_is_spec s a1 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a1 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3

theorem case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_1
  store_step with CtorSpec.eo_re_2eallchar.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_a2 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a3 h_v2 dropping h_a2 h_v8 he_v9 hinv3 e_v9 s3 v8
  case_again hinv4 hG with h_a0 h_v2 h_v9 h_a3 in EoCases.__str_mk_str_in_re_sigma_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$str_mk_str_in_re_sigma_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3

theorem case_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  store_step with CtorSpec.eo_re_2e_2a.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  store_step with CtorSpec.eo_re_2eallchar.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v9 dropping h_v10 h_v8 hinv2 s2 v10 v8
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v11 h_v9 hinv3 s3 v11 v9
  case_again hinv4 hG with h_a0 h_v2 h_a2 h_v12 in EoCases.__str_mk_str_in_re_sigma_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- Case 2 of `$str_mk_str_in_re_sigma_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = some (__str_mk_str_in_re_sigma_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_sigma_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__str_mk_str_in_re_sigma_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_mk_str_in_re_sigma_rec.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__str_mk_str_in_re_sigma_rec.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__str_mk_str_in_re_sigma_rec.case_2 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __str_mk_str_in_re_sigma_rec
  unfold EoCases.__str_mk_str_in_re_sigma_rec.case_0 EoCases.__str_mk_str_in_re_sigma_rec.case_1 EoCases.__str_mk_str_in_re_sigma_rec.case_2
  logos_eq

theorem step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          __str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3 = __str_mk_str_in_re_sigma_rec y0 y1 y2 y3
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  round_step with try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3
  round_step with try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  round_step with try_2_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 hc2 in EoCases.__str_mk_str_in_re_sigma_rec.case_0 EoCases.__str_mk_str_in_re_sigma_rec.case_1 EoCases.__str_mk_str_in_re_sigma_rec.case_2

theorem body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 →
      body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 hk hinv hrem h_a0 h_a1 h_a2 h_a3
  unfold body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_loop
  step with step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, u3, y3, hnext, hrep0, hrep1, hrep2, hrep3, heq⟩ := hr
      simp only
      have hlen : next.length = 4 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      step as ⟨b3, hb3⟩
      obtain rfl : b3 = u3 := by simp [hb3, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 b3 s1 y0 y1 y2 y3 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2  hrep3
      unfold body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1105#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__str_mk_str_in_re_sigma_rec x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_1105 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1105 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = some (__str_mk_str_in_re_sigma_star_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a2 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_a2 dropping h_v2 h_v4 hinv2 s2 v2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_eq s3 e_v6 (by rw [he_v6]; rfl) h_a2 h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_a2 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_a2 h_v6 dropping hinv4 s4
  have h_req_v17 := (show requires_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s5 v6 v7 a0 a2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v6 v7 with h_v6 h_v7 using hinv5 hG
    req_stuck h_v6 as hq_v6 using hinv5 hG
    store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_a2 dropping h_v6 h_v7 hinv5 s5 v6 v7
    store_step with CtorSpec.eo_mod.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_a2 h_v8 dropping hinv6 s6
    store_step with CtorSpec.eo_str_2elen.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_a2 h_v8 h_v9 dropping hinv7 s7
    store_step with Store.apply_rep s8 v10 a0 _ _ hinv8 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a2 h_v8 h_v9 dropping h_a0 h_v10 hinv8 s8 v10
    store_step with Store.apply_rep s9 v9 v11 _ _ hinv9 h64 h_v9 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a2 h_v8 dropping h_v11 h_v9 hinv9 s9 v11 v9
    store_step with Store.apply_rep s10 v12 a2 _ _ hinv10 h64 h_v12 h_a2 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v8 dropping h_a2 h_v12 hinv10 s10 v12
    store_step with Store.apply_rep s11 v8 v13 _ _ hinv11 h64 h_v8 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying dropping h_v13 h_v8 hinv11 s11 v13 v8
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v14 dropping hinv12 s12
    store_step with Store.apply_rep s13 v14 v15 _ _ hinv13 h64 h_v14 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying dropping h_v14 h_v15 hinv13 s13 v14 v15
    req_done hinv14 hG with h_v16 using hq_v6)
  store_step with h_req_v17 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying dropping h_a2 h_req_v17 h_v6 h_v7 hinv5 s5 v6 v7
  case_done hinv15 hG with h_v17 in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- Case 0 of `$str_mk_str_in_re_sigma_star_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = some (__str_mk_str_in_re_sigma_star_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  step with Store.head_is_spec s a1 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a1 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = some (__str_mk_str_in_re_sigma_star_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  store_step with CtorSpec.eo_re_2eallchar.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_a2 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 dropping h_a2 h_v8 he_v9 hinv3 e_v9 s3 v8
  case_again hinv4 hG with h_a0 h_v2 h_v9 in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$str_mk_str_in_re_sigma_star_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = some (__str_mk_str_in_re_sigma_star_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2

/-- logos's `__str_mk_str_in_re_sigma_star_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 x_a0 x_a1 x_a2, EoCases.__str_mk_str_in_re_sigma_star_rec.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_mk_str_in_re_sigma_star_rec
  unfold EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 EoCases.__str_mk_str_in_re_sigma_star_rec.case_1
  logos_eq

theorem step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2 = __str_mk_str_in_re_sigma_star_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with try_0_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with try_1_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_mk_str_in_re_sigma_star_rec.case_0 EoCases.__str_mk_str_in_re_sigma_star_rec.case_1

theorem body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_loop
  step with step_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, hnext, hrep0, hrep1, hrep2, heq⟩ := hr
      simp only
      have hlen : next.length = 3 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 s1 y0 y1 y2 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2
      unfold body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1106#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_mk_str_in_re_sigma_star_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1106 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1106 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmk_5fstr_5fin_5fre_5fsigma_5fstar_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_0 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmultiset_5foverapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_multiset_overapprox.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24str_5fmultiset_5foverapprox s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24str_5fmultiset_5foverapprox s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v8 h_v9 hinv4 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v8 h_v9 he_v10 hinv4 e_v10 s4 v7 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__str_multiset_overapprox.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_multiset_overapprox`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_0 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmultiset_5foverapprox
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_multiset_overapprox.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmultiset_5foverapprox_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_1 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmultiset_5foverapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_1
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_1
  store_step with CtorSpec.eo_str_2esubstr.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_a0 h_v1 h_v2 h_v4 h_v5 v1 v2 v4 v5
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_multiset_overapprox.case_1
  case_again hinv1 hG with h_v8 in EoCases.__str_multiset_overapprox.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 1 of `$str_multiset_overapprox`, called behind the test of its first pattern. -/
theorem try_1_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_1 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24str_5fmultiset_5foverapprox
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2esubstr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_multiset_overapprox.case_1
  · simp only [ite_true]
    exact case_1_eo__24str_5fmultiset_5foverapprox_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_2 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fmultiset_5foverapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_2
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox.case_2
  store_step with CtorSpec.eo_str_2ereplace.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v7 h_v8 dropping h_a0 h_v1 h_v4 h_v5 v1 v4 v5
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_multiset_overapprox.case_2
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with ih.eo__24str_5fmultiset_5foverapprox s2 v8 _ hinv2 h64 (hG.rem hrem) h_v8 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v8 hinv2 s2 v8
  store_step with ih.eo__24str_5fmultiset_5foverapprox s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__str_multiset_overapprox.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 2 of `$str_multiset_overapprox`, called behind the test of its first pattern. -/
theorem try_2_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_2 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24str_5fmultiset_5foverapprox
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_multiset_overapprox.case_2
  · simp only [ite_true]
    exact case_2_eo__24str_5fmultiset_5foverapprox_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_multiset_overapprox.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_multiset_overapprox.case_3 x_a0 = some (__str_multiset_overapprox y0)
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5fmultiset_5foverapprox
  have hG := Store.Grows.refl s
  store_step with ih.eo__24str_5fis_5fempty s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  have h_ite_v16 := (show if_1_eo__24str_5fmultiset_5foverapprox s1 v0 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5fmultiset_5foverapprox
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      store_step with CtorSpec.eo__40_40TypedList_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 v0
      store_step with ih.eo__24eo_5ftypeof s2 a0 _ hinv2 h64 (hG.rem hrem) h_a0 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v1 dropping
      store_step with Store.apply_mk_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v1 h_v2 v1 v2
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_1 h_v3)
    · ite_branch hbv_1
      step as ⟨e_v4, he_v4⟩
      store_step with Store.builtin_spec_is_str s1 e_v4 (by rw [he_v4]; rfl) h_a0 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 dropping h_v0 he_v4 e_v4 v0
      have h_ite_v15 := (show if_0_eo__24str_5fmultiset_5foverapprox s2 v4 a0 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24str_5fmultiset_5foverapprox
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s2
        rcases Store.boolean_value_term h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
        · ite_branch hbv_5
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 dropping h_v4 v4
          step as ⟨e_v6, he_v6⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s3 e_v6 (by rw [he_v6]; rfl) h_v5 h_a0 hinv3 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 dropping h_v5 he_v6 e_v6 v5
          store_step with ih.eo__24str_5fflatten s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 dropping h_v6 v6
          store_step with ih.eo__24str_5fmultiset_5foverapprox_5fword s5 v7 _ hinv5 h64 (hG.rem hrem) h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_5 h_v8)
        · ite_branch hbv_5
          store_step with CtorSpec.eo__40_40TypedList_2econs.constant s2 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_a0 dropping h_v4 v4
          store_step with Store.apply_rep s3 v9 a0 _ _ hinv3 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_a0 dropping h_v9 v9
          store_step with CtorSpec.eo__40_40TypedList_2econs.constant s4 hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_a0 h_v10 dropping hinv4 s4
          store_step with ih.eo__24eo_5ftypeof s5 a0 _ hinv5 h64 (hG.rem hrem) h_a0 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_a0 hinv5 s5
          store_step with ih.eo__24eo_5fnil s6 v11 v12 _ _ hinv6 h64 (hG.rem hrem) h_v11 h_v12 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v10 dropping h_v11 h_v12 hinv6 s6 v11 v12
          store_step with Store.apply_mk_rep s7 v10 v13 _ _ hinv7 h64 h_v10 h_v13 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying dropping h_v10 h_v13 hinv7 s7 v10 v13
          ite_done hinv8 hG with (eo_ite_false_rep _ hx_5 h_v14)
        · ite_branch hbv_5
          ite_stuck hinv2 hG with hx_5)
      store_step with h_ite_v15 as ⟨v15, s3, hinv3, h_v15⟩ growing hG carrying dropping h_a0 h_ite_v15 h_v4 v4
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_1 h_v15)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v16 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying dropping h_a0 h_ite_v16 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v16 in EoCases.__str_multiset_overapprox.case_3 using hn_a0

/-- logos's `__str_multiset_overapprox` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmultiset_5foverapprox.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_multiset_overapprox x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_multiset_overapprox.case_0 x_a0, EoCases.__str_multiset_overapprox.case_1 x_a0, EoCases.__str_multiset_overapprox.case_2 x_a0, EoCases.__str_multiset_overapprox.case_3 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_multiset_overapprox
  unfold EoCases.__str_multiset_overapprox.case_0 EoCases.__str_multiset_overapprox.case_1 EoCases.__str_multiset_overapprox.case_2 EoCases.__str_multiset_overapprox.case_3
  logos_eq

theorem step_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_multiset_overapprox x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __str_multiset_overapprox x_a0 = __str_multiset_overapprox y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmultiset_5foverapprox.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24str_5fmultiset_5foverapprox
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  round_step with try_0_eo__24str_5fmultiset_5foverapprox_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 hbud using hn_a0
  round_step with try_1_eo__24str_5fmultiset_5foverapprox_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 hbud using hn_a0 hc0
  round_step with try_2_eo__24str_5fmultiset_5foverapprox_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1
  round_step with case_3_eo__24str_5fmultiset_5foverapprox_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2
  round_stuck hinv5 hG using hn_a0 hc0 hc1 hc2 hc3 in EoCases.__str_multiset_overapprox.case_0 EoCases.__str_multiset_overapprox.case_1 EoCases.__str_multiset_overapprox.case_2 EoCases.__str_multiset_overapprox.case_3

theorem body_eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_multiset_overapprox x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24str_5fmultiset_5foverapprox s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_multiset_overapprox x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24str_5fmultiset_5foverapprox body_eo__24str_5fmultiset_5foverapprox_loop
  step with step_eo__24str_5fmultiset_5foverapprox_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, hnext, hrep0, heq⟩ := hr
      simp only
      have hlen : next.length = 1 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      have hrec := ihl s1.budget (by omega) b0 s1 y0 le_rfl hinv1 (hg1.rem hrem)  hrep0
      unfold body_eo__24str_5fmultiset_5foverapprox at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5fmultiset_5foverapprox_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmultiset_5foverapprox.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fmultiset_5foverapprox
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1107#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5fmultiset_5foverapprox s1 a0) (fun s' t => Represents.rep s' t (__str_multiset_overapprox x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1107 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1107 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmultiset_5foverapprox_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fmultiset_5foverapprox_5fword_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fmultiset_5foverapprox_5fword s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_multiset_overapprox_word.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox_word.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fmultiset_5foverapprox_5fword
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox_word.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_multiset_overapprox_word.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_multiset_overapprox_word.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with ih.eo__24str_5fmultiset_5foverapprox_5fword s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_mk_rep s4 v8 v9 _ _ hinv4 h64 h_v8 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv4 s4 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__str_multiset_overapprox_word.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_multiset_overapprox_word`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5fmultiset_5foverapprox_5fword_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5fmultiset_5foverapprox_5fword s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_multiset_overapprox_word.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox_word.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5fmultiset_5foverapprox_5fword
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_multiset_overapprox_word.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5fmultiset_5foverapprox_5fword_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24str_5fmultiset_5foverapprox_5fword_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fmultiset_5foverapprox_5fword s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_multiset_overapprox_word.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_multiset_overapprox_word.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fmultiset_5foverapprox_5fword
  have hG := Store.Grows.refl s
  store_step with ih.eo__24str_5fis_5fempty s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  have h_ite_v10 := (show if_0_eo__24str_5fmultiset_5foverapprox_5fword s1 v0 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fmultiset_5foverapprox_5fword
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      store_step with CtorSpec.eo__40_40TypedList_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 v0
      store_step with ih.eo__24eo_5ftypeof s2 a0 _ hinv2 h64 (hG.rem hrem) h_a0 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v1 dropping
      store_step with Store.apply_mk_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v1 h_v2 v1 v2
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_1 h_v3)
    · ite_branch hbv_1
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 dropping h_v0 v0
      store_step with Store.apply_rep s2 v4 a0 _ _ hinv2 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 dropping h_v4 v4
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v5 dropping hinv3 s3
      store_step with ih.eo__24eo_5ftypeof s4 a0 _ hinv4 h64 (hG.rem hrem) h_a0 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v5 h_v6 dropping h_a0 hinv4 s4
      store_step with ih.eo__24eo_5fnil s5 v6 v7 _ _ hinv5 h64 (hG.rem hrem) h_v6 h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v5 dropping h_v6 h_v7 hinv5 s5 v6 v7
      store_step with Store.apply_mk_rep s6 v5 v8 _ _ hinv6 h64 h_v5 h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v5 h_v8 hinv6 s6 v5 v8
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_1 h_v9)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v10 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying dropping h_a0 h_ite_v10 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v10 in EoCases.__str_multiset_overapprox_word.case_1 using hn_a0

/-- logos's `__str_multiset_overapprox_word` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fmultiset_5foverapprox_5fword.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_multiset_overapprox_word x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_multiset_overapprox_word.case_0 x_a0, EoCases.__str_multiset_overapprox_word.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_multiset_overapprox_word
  unfold EoCases.__str_multiset_overapprox_word.case_0 EoCases.__str_multiset_overapprox_word.case_1
  logos_eq

theorem body_eo__24str_5fmultiset_5foverapprox_5fword_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fmultiset_5foverapprox_5fword s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_multiset_overapprox_word x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fmultiset_5foverapprox_5fword.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fmultiset_5foverapprox_5fword
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24str_5fmultiset_5foverapprox_5fword_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24str_5fmultiset_5foverapprox_5fword_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__str_multiset_overapprox_word.case_0 EoCases.__str_multiset_overapprox_word.case_1

theorem eo__24str_5fmultiset_5foverapprox_5fword_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fmultiset_5foverapprox_5fword.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fmultiset_5foverapprox_5fword
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1108#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5fmultiset_5foverapprox_5fword s1 a0) (fun s' t => Represents.rep s' t (__str_multiset_overapprox_word x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1108 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1108 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fmultiset_5foverapprox_5fword_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5foverlap_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5foverlap_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_overlap_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_overlap_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5foverlap_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_overlap_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_overlap_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_overlap_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24str_5fis_5fcompatible s4 v9 a1 _ _ hinv4 h64 (hG.rem hrem) h_v9 h_a1 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 dropping h_v9 hinv4 s4 v9
  have h_ite_v15 := (show if_0_eo__24str_5foverlap_5frec s5 v10 v2 a1 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5foverlap_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v2 dropping h_v10 v10
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_11 h_v11)
    · ite_branch hbv_11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_a1 h_v2 dropping h_v10 v10
      store_step with ih.eo__24str_5foverlap_5frec s6 v2 a1 _ _ hinv6 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v12 dropping h_a1 h_v2 v2
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_add s7 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv7 h64 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying dropping h_v12 h_v13 he_v14 hinv7 e_v14 s7 v12 v13
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_11 h_v14)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v15 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_a1 h_ite_v15 h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v15 in EoCases.__str_overlap_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$str_overlap_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24str_5foverlap_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24str_5foverlap_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_overlap_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_overlap_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24str_5foverlap_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__str_overlap_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24str_5foverlap_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24str_5foverlap_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5foverlap_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_overlap_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_overlap_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5foverlap_5frec
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s 0#u32 (0) (by rfl) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__str_overlap_rec.case_1 using hn_a0 hn_a1

/-- logos's `__str_overlap_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5foverlap_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_overlap_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_overlap_rec.case_0 x_a0 x_a1, EoCases.__str_overlap_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_overlap_rec
  unfold EoCases.__str_overlap_rec.case_0 EoCases.__str_overlap_rec.case_1
  logos_eq

theorem body_eo__24str_5foverlap_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5foverlap_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_overlap_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5foverlap_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5foverlap_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24str_5foverlap_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5foverlap_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_overlap_rec.case_0 EoCases.__str_overlap_rec.case_1

theorem eo__24str_5foverlap_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5foverlap_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5foverlap_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1109#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5foverlap_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_overlap_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1109 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1109 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5foverlap_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
