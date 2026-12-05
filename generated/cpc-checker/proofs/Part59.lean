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
open generated generated.part0 generated.part1 generated.part2 generated.part3 generated.part4 generated.part5 generated.part6 generated.part7 generated.part8 generated.part9 generated.part10 generated.part11 generated.part12

theorem case_0_eo__24smtx_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5ftypeof_5fzero_5fextend s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_typeof_zero_extend.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_typeof_zero_extend.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5ftypeof_5fzero_5fextend
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eNumeral.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof_zero_extend.case_0
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eBitVec.destruct h_a1 as ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof_zero_extend.case_0
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s 0#u32 (0) (by scalar_tac) hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v1 h_v3 dropping h_a0 h_a1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_zleq s1 e_v5 (by rw [he_v5]; rfl) h_v4 h_v1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v1 h_v3 dropping h_v4 he_v5 hinv1 e_v5 s1 v4
  rw [← Bridge.native_zleq] at h_v5
  have h_ite_v11 := (show if_0_eo__24smtx_5ftypeof_5fzero_5fextend s2 v5 v3 v1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24smtx_5ftypeof_5fzero_5fextend
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      step as ⟨e_v6, he_v6⟩
      store_step with Store.native_spec_nat_to_int s2 e_v6 (by rw [he_v6]; rfl) h_v3 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v1 dropping h_v3 h_v5 he_v6 e_v6 v3 v5
      rw [← Bridge.native_nat_to_int] at h_v6
      step as ⟨e_v7, he_v7⟩
      store_step with Store.native_spec_zplus s3 e_v7 (by rw [he_v7]; rfl) h_v1 h_v6 hinv3 h64 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_v1 h_v6 he_v7 e_v7 v1 v6
      rw [← Bridge.native_zplus] at h_v7
      step as ⟨e_v8, he_v8⟩
      store_step with Store.native_spec_int_to_nat s4 e_v8 (by rw [he_v8]; rfl) h_v7 hinv4 h64 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_v7 he_v8 hinv4 e_v8 s4 v7
      rw [← Bridge.native_int_to_nat] at h_v8
      step as ⟨e_v9, he_v9⟩
      store_step with CtorSpec.eo__24emb_5ftsm_2eBitVec.construct s5 e_v9 (by rw [he_v9]; rfl) h_v8 hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying dropping h_v8 he_v9 hinv5 e_v9 s5 v8
      ite_done hinv6 hG with (native_ite_true_rep _ hx_6 h_v9)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s2 hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying dropping h_v1 h_v3 h_v5 hinv2 s2 v1 v3 v5
      ite_done hinv3 hG with (native_ite_false_rep _ hx_6 h_v10))
  store_step with h_ite_v11 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v1 h_v3 h_v5 hinv2 s2 v1 v3 v5
  case_done hinv3 hG with h_v11 in EoCases.__smtx_typeof_zero_extend.case_0 using

theorem case_1_eo__24smtx_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5ftypeof_5fzero_5fextend s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_typeof_zero_extend.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_typeof_zero_extend.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5ftypeof_5fzero_5fextend
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__smtx_typeof_zero_extend.case_1 using

/-- logos's `__smtx_typeof_zero_extend` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5ftypeof_5fzero_5fextend.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_typeof_zero_extend x_a0 x_a1 =
      (firstSome [EoCases.__smtx_typeof_zero_extend.case_0 x_a0 x_a1, EoCases.__smtx_typeof_zero_extend.case_1 x_a0 x_a1] default) := by
  conv => lhs; unfold __smtx_typeof_zero_extend
  unfold EoCases.__smtx_typeof_zero_extend.case_0 EoCases.__smtx_typeof_zero_extend.case_1
  logos_eq

theorem body_eo__24smtx_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5ftypeof_5fzero_5fextend s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_typeof_zero_extend x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5ftypeof_5fzero_5fextend.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5ftypeof_5fzero_5fextend
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5ftypeof_5fzero_5fextend_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5ftypeof_5fzero_5fextend_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_typeof_zero_extend.case_0 EoCases.__smtx_typeof_zero_extend.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5ftypeof_5fzero_5fextend.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5ftypeof_5fzero_5fextend
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24smtx_5ftypeof_5fzero_5fextend s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_typeof_zero_extend x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5ftypeof_5fzero_5fextend_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_0
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  case_done hinv1 hG with h_v0 in EoCases.__str_arith_entail_is_approx.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_1
  store_step with CtorSpec.eo_str_2elen.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_1
  store_step with ih.eo__24str_5farith_5fentail_5fis_5fapprox_5flen s1 v2 a1 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 h_a2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_a1 h_a2 h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  case_done hinv2 hG with h_v4 in EoCases.__str_arith_entail_is_approx.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

theorem case_2_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_2
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_2
  store_step with CtorSpec.eo_str_2eindexof.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_a1 h_a2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v2 h_v4 v1 v2 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_eq s2 e_v11 (by rw [he_v11]; rfl) h_a1 h_v10 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v10 he_v11 hinv2 e_v11 s2 v10
  have h_ite_v37 := (show if_2_eo__24str_5farith_5fentail_5fis_5fapprox s3 v11 a2 v8 a1 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5farith_5fentail_5fis_5fapprox
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_12 h_a2)
    · ite_branch hbv_12
      store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v11 v11
      store_step with Store.apply_rep s4 v12 v8 _ _ hinv4 h64 h_v12 h_v8 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v12 v12
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_eq s5 e_v14 (by rw [he_v14]; rfl) h_a1 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v13 he_v14 hinv5 e_v14 s5 v13
      have h_ite_v36 := (show if_1_eo__24str_5farith_5fentail_5fis_5fapprox s6 v14 a2 v8 v5 a1 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5farith_5fentail_5fis_5fapprox
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
        · ite_branch hbv_15
          step as ⟨e_v15, he_v15⟩
          store_step with Store.builtin_spec_not s6 e_v15 (by rw [he_v15]; rfl) h_a2 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v14 he_v15 e_v15 v14
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_15 h_v15)
        · ite_branch hbv_15
          store_step with CtorSpec.eo__2d.constant s6 hinv6 h64 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v14 v14
          store_step with CtorSpec.eo_str_2elen.constant s7 hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v16 dropping
          store_step with Store.apply_rep s8 v17 v8 _ _ hinv8 h64 h_v17 h_v8 (by ns_tac) (by ns_tac) as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v16 dropping h_v17 hinv8 s8 v17
          store_step with Store.apply_rep s9 v16 v18 _ _ hinv9 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v16 h_v18 hinv9 s9 v16 v18
          store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v20, s11, hinv11, h_v20⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v19 dropping hinv10 s10
          store_step with Store.apply_rep s11 v20 v5 _ _ hinv11 h64 h_v20 h_v5 (by ns_tac) (by ns_tac) as ⟨v21, s12, hinv12, h_v21⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v19 dropping h_v20 hinv11 s11 v20
          store_step with Store.apply_rep s12 v19 v21 _ _ hinv12 h64 h_v19 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s13, hinv13, h_v22⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v19 h_v21 hinv12 s12 v19 v21
          step as ⟨e_v23, he_v23⟩
          store_step with Store.builtin_spec_eq s13 e_v23 (by rw [he_v23]; rfl) h_a1 h_v22 hinv13 h64 as ⟨v23, s14, hinv14, h_v23⟩ growing hG carrying h_a2 h_v5 h_v8 dropping h_a1 h_v22 he_v23 hinv13 e_v23 s13 v22
          have h_ite_v35 := (show if_0_eo__24str_5farith_5fentail_5fis_5fapprox s14 v23 a2 v8 v5 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_0_eo__24str_5farith_5fentail_5fis_5fapprox
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s14
            rcases Store.boolean_value_term h_v23 with ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩
            · ite_branch hbv_24
              step as ⟨e_v24, he_v24⟩
              store_step with Store.builtin_spec_not s14 e_v24 (by rw [he_v24]; rfl) h_a2 hinv14 h64 as ⟨v24, s15, hinv15, h_v24⟩ growing hG carrying h_v5 h_v8 dropping h_a2 h_v23 he_v24 e_v24 v23
              store_step with CtorSpec.eo__3e_3d.constant s15 hinv15 h64 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_v5 h_v8 h_v24 dropping
              store_step with CtorSpec.eo_str_2elen.constant s16 hinv16 h64 as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_v5 h_v8 h_v24 h_v25 dropping hinv16 s16
              store_step with Store.apply_rep s17 v26 v8 _ _ hinv17 h64 h_v26 h_v8 (by ns_tac) (by ns_tac) as ⟨v27, s18, hinv18, h_v27⟩ growing hG carrying h_v5 h_v24 h_v25 dropping h_v26 h_v8 hinv17 s17 v26 v8
              store_step with Store.apply_rep s18 v25 v27 _ _ hinv18 h64 h_v25 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s19, hinv19, h_v28⟩ growing hG carrying h_v5 h_v24 dropping h_v25 h_v27 hinv18 s18 v25 v27
              store_step with CtorSpec.eo_str_2elen.constant s19 hinv19 h64 as ⟨v29, s20, hinv20, h_v29⟩ growing hG carrying h_v5 h_v24 h_v28 dropping hinv19 s19
              store_step with Store.apply_rep s20 v29 v5 _ _ hinv20 h64 h_v29 h_v5 (by ns_tac) (by ns_tac) as ⟨v30, s21, hinv21, h_v30⟩ growing hG carrying h_v24 h_v28 dropping h_v29 h_v5 hinv20 s20 v29 v5
              store_step with Store.apply_rep s21 v28 v30 _ _ hinv21 h64 h_v28 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s22, hinv22, h_v31⟩ growing hG carrying h_v24 dropping h_v28 h_v30 hinv21 s21 v28 v30
              store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s22 v31 _ hinv22 h64 (hG.rem hrem) h_v31 as ⟨v32, s23, hinv23, h_v32⟩ growing hG carrying h_v24 dropping h_v31 hinv22 s22 v31
              step as ⟨e_v33, he_v33⟩
              store_step with Store.builtin_spec_and s23 e_v33 (by rw [he_v33]; rfl) h_v24 h_v32 hinv23 h64 as ⟨v33, s24, hinv24, h_v33⟩ growing hG carrying dropping h_v24 h_v32 he_v33 hinv23 e_v33 s23 v24 v32
              ite_done hinv24 hG with (eo_ite_true_rep _ hx_24 h_v33)
            · ite_branch hbv_24
              store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying dropping h_v23 h_v5 h_v8 v23 v5 v8
              ite_done hinv15 hG with (eo_ite_false_rep _ hx_24 h_v34)
            · ite_branch hbv_24
              ite_stuck hinv14 hG with hx_24)
          store_step with h_ite_v35 as ⟨v35, s15, hinv15, h_v35⟩ growing hG carrying dropping h_ite_v35 h_v23 h_v5 h_v8 hinv14 s14 v23 v5 v8
          ite_done hinv15 hG with (eo_ite_false_rep _ hx_15 h_v35)
        · ite_branch hbv_15
          ite_stuck hinv6 hG with hx_15)
      store_step with h_ite_v36 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying dropping h_a1 h_ite_v36 h_v14 h_v5 h_v8 hinv6 s6 v14 v5 v8
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_12 h_v36)
    · ite_branch hbv_12
      ite_stuck hinv3 hG with hx_12)
  store_step with h_ite_v37 as ⟨v37, s4, hinv4, h_v37⟩ growing hG carrying dropping h_a1 h_ite_v37 h_v11 h_v5 h_v8 hinv3 s3 v11 v5 v8
  case_done hinv4 hG with h_v37 in EoCases.__str_arith_entail_is_approx.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_3_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_3
  store_step with CtorSpec.eo_str_2eto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 dropping h_a0 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_eq s2 e_v5 (by rw [he_v5]; rfl) h_a1 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a2 dropping h_a1 h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v7 := (show if_3_eo__24str_5farith_5fentail_5fis_5fapprox s3 v5 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24str_5farith_5fentail_5fis_5fapprox
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_6 h_a2)
    · ite_branch hbv_6
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v5 v5
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_6 h_v6)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_ite_v7 h_v5 hinv3 s3 v5
  case_done hinv4 hG with h_v7 in EoCases.__str_arith_entail_is_approx.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

theorem case_4_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_4_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_4
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_4
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_4
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_4
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_arith_entail_is_approx.case_4
  store_step with ih.eo__24str_5farith_5fentail_5fis_5fapprox s2 v5 v12 a2 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v12 h_a2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_v2 h_v9 dropping h_v11 h_v12 h_v13 h_v5 hinv2 s2 v11 v12 v13 v5
  store_step with ih.eo__24str_5farith_5fentail_5fis_5fapprox s3 v2 v9 a2 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v9 h_a2 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v14 dropping h_a2 h_v2 h_v9 hinv3 s3 v2 v9
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_and s4 e_v16 (by rw [he_v16]; rfl) h_v14 h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying dropping h_v14 h_v15 he_v16 hinv4 e_v16 s4 v14 v15
  case_done hinv5 hG with h_v16 in EoCases.__str_arith_entail_is_approx.case_4 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_5_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_5_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx.case_5
  store_step with CtorSpec.eo__2a.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v2 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx.case_5
  store_step with CtorSpec.eo__2a.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_a2 h_v5 h_v9 h_v11 h_v12 dropping h_v2 h_v4 h_v6 h_v8 hinv1 s1 v2 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_arith_entail_is_approx.case_5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by scalar_tac) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a1 h_a2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  pat_same v9 v14 with h_v9 h_v14 using hinv3 else hinv3 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_a1 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv3 else hinv3 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv3 else hinv3 hG in EoCases.__str_arith_entail_is_approx.case_5
  store_step with CtorSpec.eo__2a.constant s3 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a2 h_v5 h_v12 h_v17 h_v19 h_v20 dropping h_a1 h_v14 h_v16 h_v9 hinv3 s3 v14 v16 v9
  pat_same v19 v21 with h_v19 h_v21 using hinv4 else hinv4 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_same v20 v5 with h_v20 h_v5 using hinv4 else hinv4 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v17 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv4 else hinv4 hG in EoCases.__str_arith_entail_is_approx.case_5
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv4 else hinv4 hG in EoCases.__str_arith_entail_is_approx.case_5
  store_step with CtorSpec.eo__2a.constant s4 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a2 h_v5 h_v12 h_v24 h_v26 h_v27 dropping h_v17 h_v19 h_v20 h_v21 h_v23 hinv4 s4 v17 v19 v20 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv5 else hinv5 hG in EoCases.__str_arith_entail_is_approx.case_5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a2 h_v5 h_v12 h_v24 h_v27 dropping h_v26 h_v28 hinv5 s5 v26 v28
  pat_same v24 v29 with h_v24 h_v29 using hinv6 else hinv6 hG in EoCases.__str_arith_entail_is_approx.case_5
  step as ⟨e_v30, he_v30⟩
  store_step with Store.builtin_spec_is_neg s6 e_v30 (by rw [he_v30]; rfl) h_v5 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a2 h_v12 h_v27 dropping h_v24 h_v29 h_v5 he_v30 hinv6 e_v30 s6 v24 v29 v5
  have h_ite_v34 := (show if_4_eo__24str_5farith_5fentail_5fis_5fapprox s7 v30 a2 v12 v27 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24str_5farith_5fentail_5fis_5fapprox
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    rcases Store.boolean_value_term h_v30 with ⟨hx_31, hbv_31⟩ | ⟨hx_31, hbv_31⟩ | ⟨hx_31, hbv_31⟩
    · ite_branch hbv_31
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_not s7 e_v31 (by rw [he_v31]; rfl) h_a2 hinv7 h64 as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_a2 h_v12 h_v27 dropping h_v30 he_v31 e_v31 v30
      store_step with ih.eo__24str_5farith_5fentail_5fis_5fapprox s8 v12 v27 v31 _ _ _ hinv8 h64 (hG.rem hrem) h_v12 h_v27 h_v31 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_a2 h_v12 h_v27 dropping h_v31 v31
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_31 h_v32)
    · ite_branch hbv_31
      store_step with ih.eo__24str_5farith_5fentail_5fis_5fapprox s7 v12 v27 a2 _ _ _ hinv7 h64 (hG.rem hrem) h_v12 h_v27 h_a2 as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying dropping h_a2 h_v12 h_v27 h_v30 v12 v27 v30
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_31 h_v33)
    · ite_branch hbv_31
      ite_stuck hinv7 hG with hx_31)
  store_step with h_ite_v34 as ⟨v34, s8, hinv8, h_v34⟩ growing hG carrying dropping h_ite_v34 h_v12 h_v27 h_v30 hinv7 s7 v12 v27 v30
  case_done hinv8 hG with h_v34 in EoCases.__str_arith_entail_is_approx.case_5 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24 hn_v26 hn_v27

theorem cases_0_0_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1 hn_a2
  group_step with case_1_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] = [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hn_a2 hl_0
  group_step with case_2_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] = [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1
  group_step with case_3_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] = [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2 = none ∧ EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hn_a2
  group_step with case_5_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] = [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hn_a1 hn_a2 hl_4
  group_none hinv2 hG with ⟨hl_4, hl_5⟩

/-- logos's fall-through helpers of `__str_arith_entail_is_approx`, each the program's cases from its first on. -/
theorem eo__24str_5farith_5fentail_5fis_5fapprox.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___str_arith_entail_is_approx x_a0 x_a1 x_a2 =
      firstSome [EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___str_arith_entail_is_approx
  unfold EoCases.__str_arith_entail_is_approx.case_1 EoCases.__str_arith_entail_is_approx.case_2 EoCases.__str_arith_entail_is_approx.case_3 EoCases.__str_arith_entail_is_approx.case_4 EoCases.__str_arith_entail_is_approx.case_5
  logos_eq_deep

/-- logos's `__str_arith_entail_is_approx` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5farith_5fentail_5fis_5fapprox.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_arith_entail_is_approx x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_arith_entail_is_approx
  unfold EoCases.__str_arith_entail_is_approx.case_0
  have hn := eo__24str_5farith_5fentail_5fis_5fapprox.helper_1
  logos_eq_deep

theorem body_eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5farith_5fentail_5fis_5fapprox s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_arith_entail_is_approx x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5farith_5fentail_5fis_5fapprox.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5farith_5fentail_5fis_5fapprox
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  body_group_step with cases_0_0_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] = [] ++ [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0 hn_a1 hn_a2
  body_group_step with cases_0_1_eo__24str_5farith_5fentail_5fis_5fapprox_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] = [EoCases.__str_arith_entail_is_approx.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_2 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__str_arith_entail_is_approx.case_4 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx.case_5 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_4, hl_5⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 in EoCases.__str_arith_entail_is_approx.case_0 EoCases.__str_arith_entail_is_approx.case_1 EoCases.__str_arith_entail_is_approx.case_2 EoCases.__str_arith_entail_is_approx.case_3 EoCases.__str_arith_entail_is_approx.case_4 EoCases.__str_arith_entail_is_approx.case_5

theorem eo__24str_5farith_5fentail_5fis_5fapprox_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5farith_5fentail_5fis_5fapprox.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5farith_5fentail_5fis_5fapprox
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1077#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5farith_5fentail_5fis_5fapprox s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_arith_entail_is_approx x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1077 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1077 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5farith_5fentail_5fis_5fapprox_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx_len.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx_len.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx_len.case_0
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_eq s1 e_v10 (by rw [he_v10]; rfl) h_a1 h_v2 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v7 h_v9 he_v10 hinv1 e_v10 s1 v7 v9
  have h_ite_v66 := (show if_6_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s2 v10 a2 v5 v8 v2 a1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_6_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      have h_ite_v29 := (show if_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s2 a2 v5 v8 v2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s2
        rcases Store.boolean_value_term h_a2 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v10 v10
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s3 v11 _ hinv3 h64 (hG.rem hrem) h_v11 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v11 v11
          store_step with CtorSpec.eo__3e_3d.constant s4 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 dropping
          store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v13 dropping
          store_step with Store.apply_rep s6 v14 v8 _ _ hinv6 h64 h_v14 h_v8 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_v14 v14
          store_step with Store.apply_rep s7 v13 v15 _ _ hinv7 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 dropping h_v13 h_v15 v13 v15
          store_step with CtorSpec.eo__2b.constant s8 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 dropping
          store_step with Store.apply_rep s9 v17 v5 _ _ hinv9 h64 h_v17 h_v5 (by ns_tac) (by ns_tac) as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 dropping h_v17 v17
          store_step with CtorSpec.eo__2b.constant s10 hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 h_v18 dropping
          store_step with Store.apply_rep s11 v19 v2 _ _ hinv11 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 h_v18 dropping h_v19 v19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by scalar_tac) hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 h_v18 h_v20 dropping
          store_step with Store.apply_rep s13 v20 v21 _ _ hinv13 h64 h_v20 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 h_v18 dropping h_v20 h_v21 v20 v21
          store_step with Store.apply_rep s14 v18 v22 _ _ hinv14 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 h_v16 dropping h_v18 h_v22 v18 v22
          store_step with Store.apply_rep s15 v16 v23 _ _ hinv15 h64 h_v16 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 dropping h_v16 h_v23 v16 v23
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s16 v24 _ hinv16 h64 (hG.rem hrem) h_v24 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v12 dropping h_v24 v24
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_and s17 e_v26 (by rw [he_v26]; rfl) h_v12 h_v25 hinv17 h64 as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v12 h_v25 he_v26 e_v26 v12 v25
          ite_done hinv18 hG with (eo_ite_true_rep _ hx_11 h_v26)
        · ite_branch hbv_11
          store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v27, s3, hinv3, h_v27⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v10 v10
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s3 v27 _ hinv3 h64 (hG.rem hrem) h_v27 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v27 v27
          ite_done hinv4 hG with (eo_ite_false_rep _ hx_11 h_v28)
        · ite_branch hbv_11
          ite_stuck hinv2 hG with hx_11)
      store_step with h_ite_v29 as ⟨v29, s3, hinv3, h_v29⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_ite_v29 h_v10 v10
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_11 h_v29)
    · ite_branch hbv_11
      store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v30, s3, hinv3, h_v30⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v10 v10
      store_step with Store.apply_rep s3 v30 v8 _ _ hinv3 h64 h_v30 h_v8 (by ns_tac) (by ns_tac) as ⟨v31, s4, hinv4, h_v31⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v30 v30
      step as ⟨e_v32, he_v32⟩
      store_step with Store.builtin_spec_eq s4 e_v32 (by rw [he_v32]; rfl) h_a1 h_v31 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v31 he_v32 hinv4 e_v32 s4 v31
      have h_ite_v65 := (show if_5_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s5 v32 a2 v8 v5 a1 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_5_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
        · ite_branch hbv_33
          step as ⟨e_v33, he_v33⟩
          store_step with Store.builtin_spec_not s5 e_v33 (by rw [he_v33]; rfl) h_a2 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v32 he_v33 e_v33 v32
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_33 h_v33)
        · ite_branch hbv_33
          store_step with CtorSpec.eo__2d.constant s5 hinv5 h64 as ⟨v34, s6, hinv6, h_v34⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v32 v32
          store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v35, s7, hinv7, h_v35⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v34 dropping
          store_step with Store.apply_rep s7 v35 v8 _ _ hinv7 h64 h_v35 h_v8 (by ns_tac) (by ns_tac) as ⟨v36, s8, hinv8, h_v36⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v34 dropping h_v35 hinv7 s7 v35
          store_step with Store.apply_rep s8 v34 v36 _ _ hinv8 h64 h_v34 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s9, hinv9, h_v37⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v34 h_v36 hinv8 s8 v34 v36
          store_step with Store.apply_rep s9 v37 v5 _ _ hinv9 h64 h_v37 h_v5 (by ns_tac) (by ns_tac) as ⟨v38, s10, hinv10, h_v38⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v37 hinv9 s9 v37
          step as ⟨e_v39, he_v39⟩
          store_step with Store.builtin_spec_eq s10 e_v39 (by rw [he_v39]; rfl) h_a1 h_v38 hinv10 h64 as ⟨v39, s11, hinv11, h_v39⟩ growing hG carrying h_a2 h_v2 h_v5 h_v8 dropping h_a1 h_v38 he_v39 hinv10 e_v39 s10 v38
          have h_ite_v64 := (show if_4_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s11 v39 a2 v5 v2 v8 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_4_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s11
            rcases Store.boolean_value_term h_v39 with ⟨hx_40, hbv_40⟩ | ⟨hx_40, hbv_40⟩ | ⟨hx_40, hbv_40⟩
            · ite_branch hbv_40
              have h_ite_v62 := (show if_3_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s11 a2 v5 v2 v8 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_3_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s11
                rcases Store.boolean_value_term h_a2 with ⟨hx_40, hbv_40⟩ | ⟨hx_40, hbv_40⟩ | ⟨hx_40, hbv_40⟩
                · ite_branch hbv_40
                  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v40, s12, hinv12, h_v40⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a2 h_v39 v39
                  store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s12 v40 _ hinv12 h64 (hG.rem hrem) h_v40 as ⟨v41, s13, hinv13, h_v41⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v40 v40
                  store_step with CtorSpec.eo__3e_3d.constant s13 hinv13 h64 as ⟨v42, s14, hinv14, h_v42⟩ growing hG carrying h_v2 h_v5 h_v8 h_v41 dropping
                  store_step with CtorSpec.eo__2b.constant s14 hinv14 h64 as ⟨v43, s15, hinv15, h_v43⟩ growing hG carrying h_v2 h_v5 h_v8 h_v41 h_v42 dropping
                  store_step with Store.apply_rep s15 v43 v5 _ _ hinv15 h64 h_v43 h_v5 (by ns_tac) (by ns_tac) as ⟨v44, s16, hinv16, h_v44⟩ growing hG carrying h_v2 h_v5 h_v8 h_v41 h_v42 dropping h_v43 v43
                  store_step with CtorSpec.eo__2b.constant s16 hinv16 h64 as ⟨v45, s17, hinv17, h_v45⟩ growing hG carrying h_v2 h_v5 h_v8 h_v41 h_v42 h_v44 dropping
                  store_step with Store.apply_rep s17 v45 v2 _ _ hinv17 h64 h_v45 h_v2 (by ns_tac) (by ns_tac) as ⟨v46, s18, hinv18, h_v46⟩ growing hG carrying h_v5 h_v8 h_v41 h_v42 h_v44 dropping h_v2 h_v45 v2 v45
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by scalar_tac) hinv18 h64 as ⟨v47, s19, hinv19, h_v47⟩ growing hG carrying h_v5 h_v8 h_v41 h_v42 h_v44 h_v46 dropping hinv18 s18
                  store_step with Store.apply_rep s19 v46 v47 _ _ hinv19 h64 h_v46 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s20, hinv20, h_v48⟩ growing hG carrying h_v5 h_v8 h_v41 h_v42 h_v44 dropping h_v46 h_v47 hinv19 s19 v46 v47
                  store_step with Store.apply_rep s20 v44 v48 _ _ hinv20 h64 h_v44 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s21, hinv21, h_v49⟩ growing hG carrying h_v5 h_v8 h_v41 h_v42 dropping h_v44 h_v48 hinv20 s20 v44 v48
                  store_step with Store.apply_rep s21 v42 v49 _ _ hinv21 h64 h_v42 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s22, hinv22, h_v50⟩ growing hG carrying h_v5 h_v8 h_v41 dropping h_v42 h_v49 hinv21 s21 v42 v49
                  store_step with CtorSpec.eo_str_2elen.constant s22 hinv22 h64 as ⟨v51, s23, hinv23, h_v51⟩ growing hG carrying h_v5 h_v8 h_v41 h_v50 dropping hinv22 s22
                  store_step with Store.apply_rep s23 v51 v8 _ _ hinv23 h64 h_v51 h_v8 (by ns_tac) (by ns_tac) as ⟨v52, s24, hinv24, h_v52⟩ growing hG carrying h_v5 h_v8 h_v41 h_v50 dropping h_v51 hinv23 s23 v51
                  store_step with Store.apply_rep s24 v50 v52 _ _ hinv24 h64 h_v50 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s25, hinv25, h_v53⟩ growing hG carrying h_v5 h_v8 h_v41 dropping h_v50 h_v52 hinv24 s24 v50 v52
                  store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s25 v53 _ hinv25 h64 (hG.rem hrem) h_v53 as ⟨v54, s26, hinv26, h_v54⟩ growing hG carrying h_v5 h_v8 h_v41 dropping h_v53 hinv25 s25 v53
                  step as ⟨e_v55, he_v55⟩
                  store_step with Store.builtin_spec_and s26 e_v55 (by rw [he_v55]; rfl) h_v41 h_v54 hinv26 h64 as ⟨v55, s27, hinv27, h_v55⟩ growing hG carrying h_v5 h_v8 dropping h_v41 h_v54 he_v55 hinv26 e_v55 s26 v41 v54
                  ite_done hinv27 hG with (eo_ite_true_rep _ hx_40 h_v55)
                · ite_branch hbv_40
                  store_step with CtorSpec.eo__3e_3d.constant s11 hinv11 h64 as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_v5 h_v8 dropping h_a2 h_v2 h_v39 v2 v39
                  store_step with CtorSpec.eo_str_2elen.constant s12 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_v5 h_v8 h_v56 dropping
                  store_step with Store.apply_rep s13 v57 v8 _ _ hinv13 h64 h_v57 h_v8 (by ns_tac) (by ns_tac) as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying h_v5 h_v56 dropping h_v57 h_v8 hinv13 s13 v57 v8
                  store_step with Store.apply_rep s14 v56 v58 _ _ hinv14 h64 h_v56 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s15, hinv15, h_v59⟩ growing hG carrying h_v5 dropping h_v56 h_v58 hinv14 s14 v56 v58
                  store_step with Store.apply_rep s15 v59 v5 _ _ hinv15 h64 h_v59 h_v5 (by ns_tac) (by ns_tac) as ⟨v60, s16, hinv16, h_v60⟩ growing hG carrying dropping h_v5 h_v59 hinv15 s15 v5 v59
                  store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s16 v60 _ hinv16 h64 (hG.rem hrem) h_v60 as ⟨v61, s17, hinv17, h_v61⟩ growing hG carrying dropping h_v60 hinv16 s16 v60
                  ite_done hinv17 hG with (eo_ite_false_rep _ hx_40 h_v61)
                · ite_branch hbv_40
                  ite_stuck hinv11 hG with hx_40)
              store_step with h_ite_v62 as ⟨v62, s12, hinv12, h_v62⟩ growing hG carrying dropping h_ite_v62 h_v2 h_v39 h_v5 h_v8 v2 v39 v5 v8
              ite_done hinv12 hG with (eo_ite_true_rep _ hx_40 h_v62)
            · ite_branch hbv_40
              store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v63, s12, hinv12, h_v63⟩ growing hG carrying dropping h_v2 h_v39 h_v5 h_v8 v2 v39 v5 v8
              ite_done hinv12 hG with (eo_ite_false_rep _ hx_40 h_v63)
            · ite_branch hbv_40
              ite_stuck hinv11 hG with hx_40)
          store_step with h_ite_v64 as ⟨v64, s12, hinv12, h_v64⟩ growing hG carrying dropping h_ite_v64 h_v2 h_v39 h_v5 h_v8 hinv11 s11 v2 v39 v5 v8
          ite_done hinv12 hG with (eo_ite_false_rep _ hx_33 h_v64)
        · ite_branch hbv_33
          ite_stuck hinv5 hG with hx_33)
      store_step with h_ite_v65 as ⟨v65, s6, hinv6, h_v65⟩ growing hG carrying dropping h_a1 h_ite_v65 h_v2 h_v32 h_v5 h_v8 hinv5 s5 v2 v32 v5 v8
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_11 h_v65)
    · ite_branch hbv_11
      ite_stuck hinv2 hG with hx_11)
  store_step with h_ite_v66 as ⟨v66, s3, hinv3, h_v66⟩ growing hG carrying dropping h_a1 h_ite_v66 h_v10 h_v2 h_v5 h_v8 hinv2 s2 v10 v2 v5 v8
  case_done hinv3 hG with h_v66 in EoCases.__str_arith_entail_is_approx_len.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx_len.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx_len.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_1
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_1
  store_step with CtorSpec.eo_str_2ereplace.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx_len.case_1
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with Store.apply_rep s2 v10 v8 _ _ hinv2 h64 h_v10 h_v8 (by ns_tac) (by ns_tac) as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v10 hinv2 s2 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s3 e_v12 (by rw [he_v12]; rfl) h_a1 h_v11 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v11 he_v12 hinv3 e_v12 s3 v11
  have h_ite_v63 := (show if_12_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s4 v12 a2 v2 v5 v8 a1 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_12_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      have h_ite_v38 := (show if_8_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s4 a2 v2 v5 v8 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_8_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_a2 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
        · ite_branch hbv_13
          store_step with CtorSpec.eo__3e_3d.constant s4 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v12 v12
          store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v13 dropping
          store_step with Store.apply_rep s6 v14 v2 _ _ hinv6 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v13 dropping h_v14 v14
          store_step with Store.apply_rep s7 v13 v15 _ _ hinv7 h64 h_v13 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v13 h_v15 v13 v15
          store_step with CtorSpec.eo_str_2elen.constant s8 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v16 dropping
          store_step with Store.apply_rep s9 v17 v5 _ _ hinv9 h64 h_v17 h_v5 (by ns_tac) (by ns_tac) as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v16 dropping h_v17 v17
          store_step with Store.apply_rep s10 v16 v18 _ _ hinv10 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v16 h_v18 v16 v18
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s11 v19 _ hinv11 h64 (hG.rem hrem) h_v19 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v19 v19
          store_step with CtorSpec.eo__3e_3d.constant s12 hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 dropping
          store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 h_v21 dropping
          store_step with Store.apply_rep s14 v22 v2 _ _ hinv14 h64 h_v22 h_v2 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 h_v21 dropping h_v22 v22
          store_step with Store.apply_rep s15 v21 v23 _ _ hinv15 h64 h_v21 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 dropping h_v21 h_v23 v21 v23
          store_step with CtorSpec.eo_str_2elen.constant s16 hinv16 h64 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 h_v24 dropping
          store_step with Store.apply_rep s17 v25 v8 _ _ hinv17 h64 h_v25 h_v8 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 h_v24 dropping h_v25 v25
          store_step with Store.apply_rep s18 v24 v26 _ _ hinv18 h64 h_v24 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 dropping h_v24 h_v26 v24 v26
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s19 v27 _ hinv19 h64 (hG.rem hrem) h_v27 as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v20 dropping h_v27 v27
          step as ⟨e_v29, he_v29⟩
          store_step with Store.builtin_spec_or s20 e_v29 (by rw [he_v29]; rfl) h_v20 h_v28 hinv20 h64 as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v20 h_v28 he_v29 e_v29 v20 v28
          ite_done hinv21 hG with (eo_ite_true_rep _ hx_13 h_v29)
        · ite_branch hbv_13
          store_step with CtorSpec.eo__3e_3d.constant s4 hinv4 h64 as ⟨v30, s5, hinv5, h_v30⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v12 v12
          store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v31, s6, hinv6, h_v31⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v30 dropping
          store_step with Store.apply_rep s6 v31 v5 _ _ hinv6 h64 h_v31 h_v5 (by ns_tac) (by ns_tac) as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v30 dropping h_v31 v31
          store_step with Store.apply_rep s7 v30 v32 _ _ hinv7 h64 h_v30 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v30 h_v32 v30 v32
          store_step with CtorSpec.eo_str_2elen.constant s8 hinv8 h64 as ⟨v34, s9, hinv9, h_v34⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v33 dropping
          store_step with Store.apply_rep s9 v34 v2 _ _ hinv9 h64 h_v34 h_v2 (by ns_tac) (by ns_tac) as ⟨v35, s10, hinv10, h_v35⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v33 dropping h_v34 v34
          store_step with Store.apply_rep s10 v33 v35 _ _ hinv10 h64 h_v33 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s11, hinv11, h_v36⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v33 h_v35 v33 v35
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s11 v36 _ hinv11 h64 (hG.rem hrem) h_v36 as ⟨v37, s12, hinv12, h_v37⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v36 v36
          ite_done hinv12 hG with (eo_ite_false_rep _ hx_13 h_v37)
        · ite_branch hbv_13
          ite_stuck hinv4 hG with hx_13)
      store_step with h_ite_v38 as ⟨v38, s5, hinv5, h_v38⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_ite_v38 h_v12 v12
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_13 h_v38)
    · ite_branch hbv_13
      store_step with CtorSpec.eo__2b.constant s4 hinv4 h64 as ⟨v39, s5, hinv5, h_v39⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v12 v12
      store_step with CtorSpec.eo_str_2elen.constant s5 hinv5 h64 as ⟨v40, s6, hinv6, h_v40⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v39 dropping
      store_step with Store.apply_rep s6 v40 v8 _ _ hinv6 h64 h_v40 h_v8 (by ns_tac) (by ns_tac) as ⟨v41, s7, hinv7, h_v41⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v39 dropping h_v40 hinv6 s6 v40
      store_step with Store.apply_rep s7 v39 v41 _ _ hinv7 h64 h_v39 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s8, hinv8, h_v42⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping h_v39 h_v41 hinv7 s7 v39 v41
      store_step with CtorSpec.eo__2b.constant s8 hinv8 h64 as ⟨v43, s9, hinv9, h_v43⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v42 dropping hinv8 s8
      store_step with CtorSpec.eo_str_2elen.constant s9 hinv9 h64 as ⟨v44, s10, hinv10, h_v44⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 h_v42 h_v43 dropping hinv9 s9
      store_step with Store.apply_rep s10 v44 v2 _ _ hinv10 h64 h_v44 h_v2 (by ns_tac) (by ns_tac) as ⟨v45, s11, hinv11, h_v45⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v42 h_v43 dropping h_v2 h_v44 hinv10 s10 v2 v44
      store_step with Store.apply_rep s11 v43 v45 _ _ hinv11 h64 h_v43 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s12, hinv12, h_v46⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v42 dropping h_v43 h_v45 hinv11 s11 v43 v45
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by scalar_tac) hinv12 h64 as ⟨v47, s13, hinv13, h_v47⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v42 h_v46 dropping hinv12 s12
      store_step with Store.apply_rep s13 v46 v47 _ _ hinv13 h64 h_v46 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s14, hinv14, h_v48⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v42 dropping h_v46 h_v47 hinv13 s13 v46 v47
      store_step with Store.apply_rep s14 v42 v48 _ _ hinv14 h64 h_v42 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s15, hinv15, h_v49⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v42 h_v48 hinv14 s14 v42 v48
      step as ⟨e_v50, he_v50⟩
      store_step with Store.builtin_spec_eq s15 e_v50 (by rw [he_v50]; rfl) h_a1 h_v49 hinv15 h64 as ⟨v50, s16, hinv16, h_v50⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v49 he_v50 hinv15 e_v50 s15 v49
      have h_ite_v62 := (show if_10_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s16 v50 a2 v8 v5 a1 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_10_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s16
        rcases Store.boolean_value_term h_v50 with ⟨hx_51, hbv_51⟩ | ⟨hx_51, hbv_51⟩ | ⟨hx_51, hbv_51⟩
        · ite_branch hbv_51
          step as ⟨e_v51, he_v51⟩
          store_step with Store.builtin_spec_not s16 e_v51 (by rw [he_v51]; rfl) h_a2 hinv16 h64 as ⟨v51, s17, hinv17, h_v51⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v50 he_v51 e_v51 v50
          ite_done hinv17 hG with (eo_ite_true_rep _ hx_51 h_v51)
        · ite_branch hbv_51
          store_step with CtorSpec.eo__2d.constant s16 hinv16 h64 as ⟨v52, s17, hinv17, h_v52⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 dropping h_v50 v50
          store_step with CtorSpec.eo_str_2elen.constant s17 hinv17 h64 as ⟨v53, s18, hinv18, h_v53⟩ growing hG carrying h_a1 h_a2 h_v5 h_v8 h_v52 dropping
          store_step with Store.apply_rep s18 v53 v8 _ _ hinv18 h64 h_v53 h_v8 (by ns_tac) (by ns_tac) as ⟨v54, s19, hinv19, h_v54⟩ growing hG carrying h_a1 h_a2 h_v5 h_v52 dropping h_v53 h_v8 hinv18 s18 v53 v8
          store_step with Store.apply_rep s19 v52 v54 _ _ hinv19 h64 h_v52 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s20, hinv20, h_v55⟩ growing hG carrying h_a1 h_a2 h_v5 dropping h_v52 h_v54 hinv19 s19 v52 v54
          store_step with CtorSpec.eo_str_2elen.constant s20 hinv20 h64 as ⟨v56, s21, hinv21, h_v56⟩ growing hG carrying h_a1 h_a2 h_v5 h_v55 dropping hinv20 s20
          store_step with Store.apply_rep s21 v56 v5 _ _ hinv21 h64 h_v56 h_v5 (by ns_tac) (by ns_tac) as ⟨v57, s22, hinv22, h_v57⟩ growing hG carrying h_a1 h_a2 h_v55 dropping h_v5 h_v56 hinv21 s21 v5 v56
          store_step with Store.apply_rep s22 v55 v57 _ _ hinv22 h64 h_v55 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s23, hinv23, h_v58⟩ growing hG carrying h_a1 h_a2 dropping h_v55 h_v57 hinv22 s22 v55 v57
          step as ⟨e_v59, he_v59⟩
          store_step with Store.builtin_spec_eq s23 e_v59 (by rw [he_v59]; rfl) h_a1 h_v58 hinv23 h64 as ⟨v59, s24, hinv24, h_v59⟩ growing hG carrying h_a2 dropping h_a1 h_v58 he_v59 hinv23 e_v59 s23 v58
          have h_ite_v61 := (show if_9_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s24 v59 a2 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_9_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s24
            rcases Store.boolean_value_term h_v59 with ⟨hx_60, hbv_60⟩ | ⟨hx_60, hbv_60⟩ | ⟨hx_60, hbv_60⟩
            · ite_branch hbv_60
              ite_done hinv24 hG with (eo_ite_true_rep _ hx_60 h_a2)
            · ite_branch hbv_60
              store_step with Store.literal_boolean_spec s24 false hinv24 h64 as ⟨v60, s25, hinv25, h_v60⟩ growing hG carrying dropping h_v59 v59
              ite_done hinv25 hG with (eo_ite_false_rep _ hx_60 h_v60)
            · ite_branch hbv_60
              ite_stuck hinv24 hG with hx_60)
          store_step with h_ite_v61 as ⟨v61, s25, hinv25, h_v61⟩ growing hG carrying dropping h_ite_v61 h_v59 hinv24 s24 v59
          ite_done hinv25 hG with (eo_ite_false_rep _ hx_51 h_v61)
        · ite_branch hbv_51
          ite_stuck hinv16 hG with hx_51)
      store_step with h_ite_v62 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying dropping h_a1 h_ite_v62 h_v5 h_v50 h_v8 hinv16 s16 v5 v50 v8
      ite_done hinv17 hG with (eo_ite_false_rep _ hx_13 h_v62)
    · ite_branch hbv_13
      ite_stuck hinv4 hG with hx_13)
  store_step with h_ite_v63 as ⟨v63, s5, hinv5, h_v63⟩ growing hG carrying dropping h_a1 h_ite_v63 h_v12 h_v2 h_v5 h_v8 hinv4 s4 v12 v2 v5 v8
  case_done hinv5 hG with h_v63 in EoCases.__str_arith_entail_is_approx_len.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_2_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_is_approx_len.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_is_approx_len.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_is_approx_len.case_2
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_is_approx_len.case_2
  store_step with CtorSpec.eo__2b.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 hinv2 s2 v4
  store_step with CtorSpec.eo__2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping hinv3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v6 dropping hinv4 s4
  store_step with Store.apply_rep s5 v6 v7 _ _ hinv5 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v6 h_v7 hinv5 s5 v6 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 h_v8 dropping hinv6 s6
  store_step with Store.apply_rep s7 v8 v9 _ _ hinv7 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v8 h_v9 hinv7 s7 v8 v9
  store_step with Store.apply_rep s8 v5 v10 _ _ hinv8 h64 h_v5 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v10 h_v5 hinv8 s8 v10 v5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s9 e_v12 (by rw [he_v12]; rfl) h_a1 h_v11 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v11 he_v12 hinv9 e_v12 s9 v11
  have h_ite_v33 := (show if_15_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s10 v12 a2 v2 a1 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_15_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s10
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_not s10 e_v13 (by rw [he_v13]; rfl) h_a2 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v12 he_v13 e_v13 v12
      store_step with ih.eo__24get_5farith_5fpoly_5fnorm s11 v2 _ hinv11 h64 (hG.rem hrem) h_v2 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a1 h_a2 h_v2 h_v13 dropping
      store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s12 v14 _ hinv12 h64 (hG.rem hrem) h_v14 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a1 h_a2 h_v2 h_v13 dropping h_v14 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_and s13 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v13 h_v15 he_v16 e_v16 v13 v15
      ite_done hinv14 hG with (eo_ite_true_rep _ hx_13 h_v16)
    · ite_branch hbv_13
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_eq s10 e_v17 (by rw [he_v17]; rfl) h_a1 h_v2 hinv10 h64 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v12 he_v17 e_v17 v12
      have h_ite_v32 := (show if_14_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s11 v17 a2 v2 a1 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_14_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s11
        rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
        · ite_branch hbv_18
          step as ⟨e_v18, he_v18⟩
          store_step with Store.builtin_spec_not s11 e_v18 (by rw [he_v18]; rfl) h_a2 hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v17 he_v18 e_v18 v17
          store_step with CtorSpec.eo__3e.constant s12 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_a1 h_a2 h_v2 h_v18 dropping
          store_step with Store.apply_rep s13 v19 v2 _ _ hinv13 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying h_a1 h_a2 h_v2 h_v18 dropping h_v19 v19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by scalar_tac) hinv14 h64 as ⟨v21, s15, hinv15, h_v21⟩ growing hG carrying h_a1 h_a2 h_v2 h_v18 h_v20 dropping
          store_step with Store.apply_rep s15 v20 v21 _ _ hinv15 h64 h_v20 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s16, hinv16, h_v22⟩ growing hG carrying h_a1 h_a2 h_v2 h_v18 dropping h_v20 h_v21 v20 v21
          store_step with ih.eo__24str_5farith_5fentail_5fsimple_5fpred s16 v22 _ hinv16 h64 (hG.rem hrem) h_v22 as ⟨v23, s17, hinv17, h_v23⟩ growing hG carrying h_a1 h_a2 h_v2 h_v18 dropping h_v22 v22
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_and s17 e_v24 (by rw [he_v24]; rfl) h_v18 h_v23 hinv17 h64 as ⟨v24, s18, hinv18, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v18 h_v23 he_v24 hinv17 e_v24 s17 v18 v23
          ite_done hinv18 hG with (eo_ite_true_rep _ hx_18 h_v24)
        · ite_branch hbv_18
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by scalar_tac) hinv11 h64 as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v17 v17
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_eq s12 e_v26 (by rw [he_v26]; rfl) h_a1 h_v25 hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_a2 h_v2 dropping h_a1 h_v25 he_v26 e_v26 v25
          have h_ite_v31 := (show if_13_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s13 v26 v2 a2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_13_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s13
            rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
            · ite_branch hbv_27
              store_step with ih.eo__24get_5farith_5fpoly_5fnorm s13 v2 _ hinv13 h64 (hG.rem hrem) h_v2 as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying h_a2 dropping h_v2 h_v26 v2 v26
              store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s14 v27 _ hinv14 h64 (hG.rem hrem) h_v27 as ⟨v28, s15, hinv15, h_v28⟩ growing hG carrying h_a2 dropping h_v27 v27
              step as ⟨e_v29, he_v29⟩
              store_step with Store.builtin_spec_and s15 e_v29 (by rw [he_v29]; rfl) h_a2 h_v28 hinv15 h64 as ⟨v29, s16, hinv16, h_v29⟩ growing hG carrying dropping h_a2 h_v28 he_v29 hinv15 e_v29 s15 v28
              ite_done hinv16 hG with (eo_ite_true_rep _ hx_27 h_v29)
            · ite_branch hbv_27
              store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying dropping h_v2 h_v26 v2 v26
              ite_done hinv14 hG with (eo_ite_false_rep _ hx_27 h_v30)
            · ite_branch hbv_27
              ite_stuck hinv13 hG with hx_27)
          store_step with h_ite_v31 as ⟨v31, s14, hinv14, h_v31⟩ growing hG carrying dropping h_ite_v31 h_v2 h_v26 hinv13 s13 v2 v26
          ite_done hinv14 hG with (eo_ite_false_rep _ hx_18 h_v31)
        · ite_branch hbv_18
          ite_stuck hinv11 hG with hx_18)
      store_step with h_ite_v32 as ⟨v32, s12, hinv12, h_v32⟩ growing hG carrying dropping h_a1 h_ite_v32 h_v17 h_v2 v17 v2
      ite_done hinv12 hG with (eo_ite_false_rep _ hx_13 h_v32)
    · ite_branch hbv_13
      ite_stuck hinv10 hG with hx_13)
  store_step with h_ite_v33 as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying dropping h_a1 h_ite_v33 h_v12 h_v2 hinv10 s10 v12 v2
  case_done hinv11 hG with h_v33 in EoCases.__str_arith_entail_is_approx_len.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- logos's `__str_arith_entail_is_approx_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5farith_5fentail_5fis_5fapprox_5flen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_arith_entail_is_approx_len x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_arith_entail_is_approx_len.case_0 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx_len.case_1 x_a0 x_a1 x_a2, EoCases.__str_arith_entail_is_approx_len.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_arith_entail_is_approx_len
  unfold EoCases.__str_arith_entail_is_approx_len.case_0 EoCases.__str_arith_entail_is_approx_len.case_1 EoCases.__str_arith_entail_is_approx_len.case_2
  logos_eq

theorem body_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_arith_entail_is_approx_len x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5farith_5fentail_5fis_5fapprox_5flen.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5farith_5fentail_5fis_5fapprox_5flen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__str_arith_entail_is_approx_len.case_0 EoCases.__str_arith_entail_is_approx_len.case_1 EoCases.__str_arith_entail_is_approx_len.case_2

theorem eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5farith_5fentail_5fis_5fapprox_5flen.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5farith_5fentail_5fis_5fapprox_5flen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5farith_5fentail_5fis_5fapprox_5flen s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_arith_entail_is_approx_len x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5farith_5fentail_5fis_5fapprox_5flen_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5farith_5fentail_5fsimple_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5farith_5fentail_5fsimple_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_simple_pred.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_simple_pred.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5farith_5fentail_5fsimple_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_pred.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_pred.case_0
  store_step with CtorSpec.eo__3e_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_pred.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 hinv4 s4 v9
  store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s5 v10 _ hinv5 h64 (hG.rem hrem) h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 hinv5 s5 v10
  case_done hinv6 hG with h_v11 in EoCases.__str_arith_entail_simple_pred.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5farith_5fentail_5fsimple_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5farith_5fentail_5fsimple_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_arith_entail_simple_pred.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_arith_entail_simple_pred.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5farith_5fentail_5fsimple_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_pred.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_pred.case_1
  store_step with CtorSpec.eo__3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_pred.case_1
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with CtorSpec.eo__2b.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v2 h_v9 hinv4 s4 v2 v9
  store_step with CtorSpec.eo__2b.constant s5 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v8 h_v10 dropping hinv5 s5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by scalar_tac) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v8 h_v10 h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v11 v12 _ _ hinv7 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v8 h_v10 dropping h_v11 h_v12 hinv7 s7 v11 v12
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by scalar_tac) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v8 h_v10 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v13 v14 _ _ hinv9 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v8 h_v10 dropping h_v13 h_v14 hinv9 s9 v13 v14
  store_step with Store.apply_rep s10 v10 v15 _ _ hinv10 h64 h_v10 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v8 dropping h_v10 h_v15 hinv10 s10 v10 v15
  store_step with Store.apply_rep s11 v8 v16 _ _ hinv11 h64 h_v8 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying dropping h_v16 h_v8 hinv11 s11 v16 v8
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s12 v17 _ hinv12 h64 (hG.rem hrem) h_v17 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying dropping h_v17 hinv12 s12 v17
  store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s13 v18 _ hinv13 h64 (hG.rem hrem) h_v18 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying dropping h_v18 hinv13 s13 v18
  case_done hinv14 hG with h_v19 in EoCases.__str_arith_entail_simple_pred.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_arith_entail_simple_pred` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5farith_5fentail_5fsimple_5fpred.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_arith_entail_simple_pred x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_arith_entail_simple_pred.case_0 x_a0, EoCases.__str_arith_entail_simple_pred.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_arith_entail_simple_pred
  unfold EoCases.__str_arith_entail_simple_pred.case_0 EoCases.__str_arith_entail_simple_pred.case_1
  logos_eq

theorem body_eo__24str_5farith_5fentail_5fsimple_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5farith_5fentail_5fsimple_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_arith_entail_simple_pred x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5farith_5fentail_5fsimple_5fpred.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5farith_5fentail_5fsimple_5fpred
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24str_5farith_5fentail_5fsimple_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24str_5farith_5fentail_5fsimple_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__str_arith_entail_simple_pred.case_0 EoCases.__str_arith_entail_simple_pred.case_1

theorem eo__24str_5farith_5fentail_5fsimple_5fpred_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5farith_5fentail_5fsimple_5fpred.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5farith_5fentail_5fsimple_5fpred
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5farith_5fentail_5fsimple_5fpred s1 a0) (fun s' t => Represents.rep s' t (__str_arith_entail_simple_pred x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5farith_5fentail_5fsimple_5fpred_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_arith_entail_simple_rec.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_arith_entail_simple_rec.case_0 x_a0 = some (__str_arith_entail_simple_rec y0)
      | core.result.Result.Ok none => EoCases.__str_arith_entail_simple_rec.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5farith_5fentail_5fsimple_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_arith_entail_simple_rec.case_0 using hn_a0

theorem case_1_eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_arith_entail_simple_rec.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_arith_entail_simple_rec.case_1 x_a0 = some (__str_arith_entail_simple_rec y0)
      | core.result.Result.Ok none => EoCases.__str_arith_entail_simple_rec.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5farith_5fentail_5fsimple_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_rec.case_1
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_1
  store_step with CtorSpec.eo__40_40mon.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__str_arith_entail_simple_rec.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__str_arith_entail_simple_rec.case_1
  pat_unapply h_v19 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__str_arith_entail_simple_rec.case_1
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_v2 h_v9 h_v16 h_v22 dropping h_v18 h_v19 h_v20 h_v23 hinv3 s3 v18 v19 v20 v23
  pat_same v22 v24 with h_v22 h_v24 using hinv4 else hinv4 hG in EoCases.__str_arith_entail_simple_rec.case_1
  store_step with CtorSpec.eo__40_40poly.constant s4 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_v2 h_v9 h_v16 dropping h_v22 h_v24 hinv4 s4 v22 v24
  store_step with CtorSpec.eo__40_40mon.constant s5 hinv5 h64 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v9 h_v16 h_v25 dropping hinv5 s5
  store_step with Store.apply_rep s6 v26 v16 _ _ hinv6 h64 h_v26 h_v16 (by ns_tac) (by ns_tac) as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v9 h_v25 dropping h_v16 h_v26 hinv6 s6 v16 v26
  store_step with Store.apply_rep s7 v27 v9 _ _ hinv7 h64 h_v27 h_v9 (by ns_tac) (by ns_tac) as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v25 dropping h_v27 h_v9 hinv7 s7 v27 v9
  store_step with Store.apply_rep s8 v25 v28 _ _ hinv8 h64 h_v25 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 dropping h_v25 h_v28 hinv8 s8 v25 v28
  store_step with Store.apply_rep s9 v29 v2 _ _ hinv9 h64 h_v29 h_v2 (by ns_tac) (by ns_tac) as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying dropping h_v2 h_v29 hinv9 s9 v2 v29
  case_again hinv10 hG with h_v30 in EoCases.__str_arith_entail_simple_rec.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23

theorem case_2_eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_arith_entail_simple_rec.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__str_arith_entail_simple_rec.case_2 x_a0 = some (__str_arith_entail_simple_rec y0)
      | core.result.Result.Ok none => EoCases.__str_arith_entail_simple_rec.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5farith_5fentail_5fsimple_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_arith_entail_simple_rec.case_2
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_2
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_2
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_arith_entail_simple_rec.case_2
  store_step with CtorSpec.eo__40_40mon.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_arith_entail_simple_rec.case_2
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__str_arith_entail_simple_rec.case_2
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v9 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 dropping h_v12 h_v14 h_v9 he_v15 hinv3 e_v15 s3 v12 v14 v9
  have h_ite_v18 := (show if_1_eo__24str_5farith_5fentail_5fsimple_5frec s4 v15 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5farith_5fentail_5fsimple_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      store_step with ih.eo__24str_5farith_5fentail_5fsimple_5frec s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying dropping h_v15 h_v2 v15 v2
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_16 h_v17)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v18 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v15 h_v2 hinv4 s4 v15 v2
  case_done hinv5 hG with h_v18 in EoCases.__str_arith_entail_simple_rec.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__str_arith_entail_simple_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5farith_5fentail_5fsimple_5frec.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_arith_entail_simple_rec x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_arith_entail_simple_rec.case_0 x_a0, EoCases.__str_arith_entail_simple_rec.case_1 x_a0, EoCases.__str_arith_entail_simple_rec.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_arith_entail_simple_rec
  unfold EoCases.__str_arith_entail_simple_rec.case_0 EoCases.__str_arith_entail_simple_rec.case_1 EoCases.__str_arith_entail_simple_rec.case_2
  logos_eq

theorem step_eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_arith_entail_simple_rec x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __str_arith_entail_simple_rec x_a0 = __str_arith_entail_simple_rec y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5farith_5fentail_5fsimple_5frec.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24str_5farith_5fentail_5fsimple_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  round_step with case_0_eo__24str_5farith_5fentail_5fsimple_5frec_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 hbud using hn_a0
  round_step with case_1_eo__24str_5farith_5fentail_5fsimple_5frec_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 hbud using hn_a0 hc0
  round_step with case_2_eo__24str_5farith_5fentail_5fsimple_5frec_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hc0 hc1 hc2 in EoCases.__str_arith_entail_simple_rec.case_0 EoCases.__str_arith_entail_simple_rec.case_1 EoCases.__str_arith_entail_simple_rec.case_2

theorem body_eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_arith_entail_simple_rec x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24str_5farith_5fentail_5fsimple_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_arith_entail_simple_rec x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24str_5farith_5fentail_5fsimple_5frec body_eo__24str_5farith_5fentail_5fsimple_5frec_loop
  step with step_eo__24str_5farith_5fentail_5fsimple_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24str_5farith_5fentail_5fsimple_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5farith_5fentail_5fsimple_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5farith_5fentail_5fsimple_5frec.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5farith_5fentail_5fsimple_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1080#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5farith_5fentail_5fsimple_5frec s1 a0) (fun s' t => Represents.rep s' t (__str_arith_entail_simple_rec x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1080 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1080 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5farith_5fentail_5fsimple_5frec_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fcase_5fconv_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fcase_5fconv_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_case_conv_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_case_conv_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fcase_5fconv_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_case_conv_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_case_conv_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_case_conv_rec.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a1 v7 with h_a1 h_v7 using hinv2 else hinv2 hG in EoCases.__str_case_conv_rec.case_0
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v5 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_a1 h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 91#u32 (91) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_z s4 e_v10 (by rw [he_v10]; rfl) h_v5 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping he_v10 hinv4 e_v10 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_to_z s6 e_v12 (by rw [he_v12]; rfl) h_v5 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v8 h_v11 dropping h_v5 he_v12 hinv6 e_v12 s6 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 64#u32 (64) (by scalar_tac) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v8 h_v11 h_v12 dropping hinv7 s7
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_gt s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v8 h_v11 dropping h_v12 h_v13 he_v14 hinv8 e_v14 s8 v12 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_and s9 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v8 dropping h_v11 h_v14 he_v15 hinv9 e_v15 s9 v11 v14
  have h_ite_v18 := (show if_0_eo__24str_5fcase_5fconv_5frec s10 v15 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fcase_5fconv_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s10
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s10 32#u32 (32) (by scalar_tac) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v8 dropping h_v15 v15
      ite_done hinv11 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_v2 h_v8 dropping h_v15 v15
      ite_done hinv11 hG with (eo_ite_false_rep _ hx_16 h_v17)
    · ite_branch hbv_16
      ite_stuck hinv10 hG with hx_16)
  store_step with h_ite_v18 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_v2 h_v8 dropping h_ite_v18 h_v15 hinv10 s10 v15
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_add s11 e_v19 (by rw [he_v19]; rfl) h_v8 h_v18 hinv11 h64 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_v2 dropping h_v18 h_v8 he_v19 hinv11 e_v19 s11 v18 v8
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_to_str s12 e_v20 (by rw [he_v20]; rfl) h_v19 hinv12 h64 as ⟨v20, s13, hinv13, h_v20⟩ growing hG carrying h_v2 dropping h_v19 he_v20 hinv12 e_v20 s12 v19
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_v2 h_v20 dropping hinv13 s13
  store_step with ih.eo__24str_5fcase_5fconv_5frec s14 v2 v21 _ _ hinv14 h64 (hG.rem hrem) h_v2 h_v21 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_v20 dropping h_v2 h_v21 hinv14 s14 v2 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_concat s15 e_v23 (by rw [he_v23]; rfl) h_v20 h_v22 hinv15 h64 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying dropping h_v20 h_v22 he_v23 hinv15 e_v23 s15 v20 v22
  case_done hinv16 hG with h_v23 in EoCases.__str_case_conv_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5fcase_5fconv_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fcase_5fconv_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_case_conv_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_case_conv_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fcase_5fconv_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_case_conv_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_case_conv_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_case_conv_rec.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a1 v7 with h_a1 h_v7 using hinv2 else hinv2 hG in EoCases.__str_case_conv_rec.case_1
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v5 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_a1 h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 123#u32 (123) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_z s4 e_v10 (by rw [he_v10]; rfl) h_v5 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping he_v10 hinv4 e_v10 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_to_z s6 e_v12 (by rw [he_v12]; rfl) h_v5 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v8 h_v11 dropping h_v5 he_v12 hinv6 e_v12 s6 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 96#u32 (96) (by scalar_tac) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v8 h_v11 h_v12 dropping hinv7 s7
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_gt s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v8 h_v11 dropping h_v12 h_v13 he_v14 hinv8 e_v14 s8 v12 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_and s9 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v8 dropping h_v11 h_v14 he_v15 hinv9 e_v15 s9 v11 v14
  have h_ite_v18 := (show if_2_eo__24str_5fcase_5fconv_5frec s10 v15 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fcase_5fconv_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s10
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s10 32#u32 (-32) (by scalar_tac) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v8 dropping h_v15 v15
      ite_done hinv11 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_v2 h_v8 dropping h_v15 v15
      ite_done hinv11 hG with (eo_ite_false_rep _ hx_16 h_v17)
    · ite_branch hbv_16
      ite_stuck hinv10 hG with hx_16)
  store_step with h_ite_v18 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_v2 h_v8 dropping h_ite_v18 h_v15 hinv10 s10 v15
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_add s11 e_v19 (by rw [he_v19]; rfl) h_v8 h_v18 hinv11 h64 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_v2 dropping h_v18 h_v8 he_v19 hinv11 e_v19 s11 v18 v8
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_to_str s12 e_v20 (by rw [he_v20]; rfl) h_v19 hinv12 h64 as ⟨v20, s13, hinv13, h_v20⟩ growing hG carrying h_v2 dropping h_v19 he_v20 hinv12 e_v20 s12 v19
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v21, s14, hinv14, h_v21⟩ growing hG carrying h_v2 h_v20 dropping hinv13 s13
  store_step with ih.eo__24str_5fcase_5fconv_5frec s14 v2 v21 _ _ hinv14 h64 (hG.rem hrem) h_v2 h_v21 as ⟨v22, s15, hinv15, h_v22⟩ growing hG carrying h_v20 dropping h_v2 h_v21 hinv14 s14 v2 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_concat s15 e_v23 (by rw [he_v23]; rfl) h_v20 h_v22 hinv15 h64 as ⟨v23, s16, hinv16, h_v23⟩ growing hG carrying dropping h_v20 h_v22 he_v23 hinv15 e_v23 s15 v20 v22
  case_done hinv16 hG with h_v23 in EoCases.__str_case_conv_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24str_5fcase_5fconv_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fcase_5fconv_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_case_conv_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_case_conv_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fcase_5fconv_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_case_conv_rec.case_2
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_case_conv_rec.case_2 using hn_a0 hn_a1

/-- logos's `__str_case_conv_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fcase_5fconv_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_case_conv_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_case_conv_rec.case_0 x_a0 x_a1, EoCases.__str_case_conv_rec.case_1 x_a0 x_a1, EoCases.__str_case_conv_rec.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_case_conv_rec
  unfold EoCases.__str_case_conv_rec.case_0 EoCases.__str_case_conv_rec.case_1 EoCases.__str_case_conv_rec.case_2
  logos_eq

theorem body_eo__24str_5fcase_5fconv_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fcase_5fconv_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_case_conv_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fcase_5fconv_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fcase_5fconv_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fcase_5fconv_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fcase_5fconv_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with case_2_eo__24str_5fcase_5fconv_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__str_case_conv_rec.case_0 EoCases.__str_case_conv_rec.case_1 EoCases.__str_case_conv_rec.case_2

theorem eo__24str_5fcase_5fconv_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fcase_5fconv_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fcase_5fconv_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1081#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fcase_5fconv_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_case_conv_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1081 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1081 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fcase_5fconv_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fcollect_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fcollect s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_collect.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_collect.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fcollect
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_collect.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_collect.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_collect.case_0
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_len s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by scalar_tac) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  have h_ite_v16 := (show if_0_eo__24str_5fcollect s4 v9 v2 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fcollect
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with ih.eo__24str_5fcollect s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v9 v9
      store_step with ih.eo__24str_5fcollect_5fmerge s5 v5 v10 _ _ hinv5 h64 (hG.rem hrem) h_v5 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 v10
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_10 h_v11)
    · ite_branch hbv_10
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v9 v9
      store_step with Store.apply_rep s5 v12 v5 _ _ hinv5 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v2 dropping h_v12 h_v5 v12 v5
      store_step with ih.eo__24str_5fcollect s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v13 dropping h_v2 hinv6 s6 v2
      store_step with Store.apply_mk_rep s7 v13 v14 _ _ hinv7 h64 h_v13 h_v14 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv7 s7 v13 v14
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_10 h_v15)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v16 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying dropping h_ite_v16 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v16 in EoCases.__str_collect.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5fcollect_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fcollect s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_collect.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_collect.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fcollect
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftypeof s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24seq_5fempty s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 hinv1 s1 v0
  have h_req_v2 := (show requires_1_eo__24str_5fcollect s2 a0 v1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24str_5fcollect
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same a0 v1 with h_a0 h_v1 using hinv2 hG
    req_stuck h_a0 as hq_a0 using hinv2 hG
    req_done hinv2 hG with h_a0 using hq_a0)
  store_step with h_req_v2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a0 h_req_v2 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__str_collect.case_1 using hn_a0

/-- logos's `__str_collect` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fcollect.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_collect x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_collect.case_0 x_a0, EoCases.__str_collect.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_collect
  unfold EoCases.__str_collect.case_0 EoCases.__str_collect.case_1
  logos_eq

theorem body_eo__24str_5fcollect_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fcollect s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_collect x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fcollect.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fcollect
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24str_5fcollect_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24str_5fcollect_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__str_collect.case_0 EoCases.__str_collect.case_1

theorem eo__24str_5fcollect_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fcollect.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fcollect
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1082#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5fcollect s1 a0) (fun s' t => Represents.rep s' t (__str_collect x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1082 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1082 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fcollect_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fcollect_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fcollect_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_collect_merge.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_collect_merge.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fcollect_5fmerge
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_collect_merge.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_collect_merge.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_collect_merge.case_0
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_str s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v18 := (show if_0_eo__24str_5fcollect_5fmerge s2 v7 a0 v5 v2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5fcollect_5fmerge
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v7 v7
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_concat s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v5 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 dropping he_v9 e_v9
      store_step with Store.apply_mk_rep s4 v8 v9 _ _ hinv4 h64 h_v8 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v8 h_v9 v8 v9
      store_step with Store.apply_mk_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v10 v10
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_8 h_v11)
    · ite_branch hbv_8
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v12, s3, hinv3, h_v12⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v7 v7
      store_step with Store.apply_rep s3 v12 a0 _ _ hinv3 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v12 v12
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv4 s4
      store_step with Store.apply_rep s5 v14 v5 _ _ hinv5 h64 h_v14 h_v5 (by ns_tac) (by ns_tac) as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v5 hinv5 s5 v14 v5
      store_step with Store.apply_rep s6 v15 v2 _ _ hinv6 h64 h_v15 h_v2 (by ns_tac) (by ns_tac) as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v13 dropping h_v15 h_v2 hinv6 s6 v15 v2
      store_step with Store.apply_rep s7 v13 v16 _ _ hinv7 h64 h_v13 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying dropping h_v13 h_v16 hinv7 s7 v13 v16
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_8 h_v17)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v18 as ⟨v18, s3, hinv3, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v18 in EoCases.__str_collect_merge.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5fcollect_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fcollect_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_collect_merge.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_collect_merge.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fcollect_5fmerge
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__str_collect_merge.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_a1 h_v0 hinv1 s1 v0
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a0 h_v1 hinv2 s2 v1
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv4 s4 v2 v3
  case_done hinv5 hG with h_v4 in EoCases.__str_collect_merge.case_1 using hn_a0 hn_a1

/-- logos's `__str_collect_merge` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fcollect_5fmerge.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_collect_merge x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_collect_merge.case_0 x_a0 x_a1, EoCases.__str_collect_merge.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_collect_merge
  unfold EoCases.__str_collect_merge.case_0 EoCases.__str_collect_merge.case_1
  logos_eq

theorem body_eo__24str_5fcollect_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fcollect_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_collect_merge x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fcollect_5fmerge.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fcollect_5fmerge
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fcollect_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fcollect_5fmerge_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_collect_merge.case_0 EoCases.__str_collect_merge.case_1

theorem eo__24str_5fcollect_5fmerge_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fcollect_5fmerge.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fcollect_5fmerge
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fcollect_5fmerge s1 a0 a1) (fun s' t => Represents.rep s' t (__str_collect_merge x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fcollect_5fmerge_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_all_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_eval_replace_all_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_1_eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_all_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_all_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_all_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a3 v7 with h_a3 h_v7 using hinv2 else hinv2 hG in EoCases.__str_eval_replace_all_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_a3 h_v7 hinv2 s2 v7
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v9 hinv4 s4 v9
  store_step with ih.eo__24str_5fis_5fprefix_5fflat s5 v10 a1 _ _ hinv5 h64 (hG.rem hrem) h_v10 h_a1 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v10 hinv5 s5 v10
  have h_ite_v19 := (show if_0_eo__24str_5feval_5freplace_5fall_5frec s6 v11 a4 v2 a1 a2 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5feval_5freplace_5fall_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by scalar_tac) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v11 v11
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_add s7 e_v13 (by rw [he_v13]; rfl) h_a4 h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v12 he_v13 e_v13 v12
      store_step with ih.eo__24str_5feval_5freplace_5fall_5frec s8 v2 a1 a2 v13 a4 _ _ _ _ _ hinv8 h64 (hG.rem hrem) h_v2 h_a1 h_a2 h_v13 h_a4 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v13 v13
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_concat s9 e_v15 (by rw [he_v15]; rfl) h_a2 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v14 he_v15 e_v15 v14
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_12 h_v15)
    · ite_branch hbv_12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24str_5feval_5freplace_5fall_5frec s7 v2 a1 a2 v16 a4 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_a1 h_a2 h_v16 h_a4 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v5 dropping h_a1 h_a2 h_a4 h_v16 h_v2 v16 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_concat s8 e_v18 (by rw [he_v18]; rfl) h_v5 h_v17 hinv8 h64 as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying dropping h_v17 h_v5 he_v18 hinv8 e_v18 s8 v17 v5
      ite_done hinv9 hG with (eo_ite_false_rep _ hx_12 h_v18)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v19 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying dropping h_a1 h_ite_v19 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v19 in EoCases.__str_eval_replace_all_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_all_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_all_rec.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_all_rec.case_2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_add s2 e_v8 (by rw [he_v8]; rfl) h_a3 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 dropping h_a3 h_v7 he_v8 hinv2 e_v8 s2 v7
  case_again hinv3 hG with h_v2 h_a1 h_a2 h_v8 h_a4 in EoCases.__str_eval_replace_all_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_eval_replace_all_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5feval_5freplace_5fall_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__str_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__str_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __str_eval_replace_all_rec
  unfold EoCases.__str_eval_replace_all_rec.case_0 EoCases.__str_eval_replace_all_rec.case_1 EoCases.__str_eval_replace_all_rec.case_2
  logos_eq

theorem step_eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    step_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          __str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 = __str_eval_replace_all_rec y0 y1 y2 y3 y4
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5feval_5freplace_5fall_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold step_eo__24str_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv1 hG
  round_step with case_0_eo__24str_5feval_5freplace_5fall_5frec_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  round_step with case_1_eo__24str_5feval_5freplace_5fall_5frec_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  round_step with case_2_eo__24str_5feval_5freplace_5fall_5frec_spec n ih s3 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2 in EoCases.__str_eval_replace_all_rec.case_0 EoCases.__str_eval_replace_all_rec.case_1 EoCases.__str_eval_replace_all_rec.case_2

theorem body_eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 a4 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 → Represents.rep s a4 x_a4 →
      body_eo__24str_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 hk hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold body_eo__24str_5feval_5freplace_5fall_5frec body_eo__24str_5feval_5freplace_5fall_5frec_loop
  step with step_eo__24str_5feval_5freplace_5fall_5frec_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, u3, y3, u4, y4, hnext, hrep0, hrep1, hrep2, hrep3, hrep4, heq⟩ := hr
      simp only
      have hlen : next.length = 5 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      step as ⟨b3, hb3⟩
      obtain rfl : b3 = u3 := by simp [hb3, hnext]
      step as ⟨b4, hb4⟩
      obtain rfl : b4 = u4 := by simp [hb4, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 b3 b4 s1 y0 y1 y2 y3 y4 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2  hrep3  hrep4
      unfold body_eo__24str_5feval_5freplace_5fall_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5feval_5freplace_5fall_5frec.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24str_5feval_5freplace_5fall_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1084#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24str_5feval_5freplace_5fall_5frec s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__str_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_1084 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      obtain rfl := Rep.functional hb4 (Represents.congr h_a4 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1084 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5feval_5freplace_5fall_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5feval_5freplace_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5feval_5freplace_5fre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_eval_replace_re.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_eval_replace_re.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5feval_5freplace_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re.case_0
  store_step with CtorSpec.eo__40_40pair.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a3 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_re.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__str_eval_replace_re.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by scalar_tac) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  pat_same v2 v8 with h_v2 h_v8 using hinv3 else hinv3 hG in EoCases.__str_eval_replace_re.case_0
  case_done hinv3 hG with h_a0 in EoCases.__str_eval_replace_re.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5feval_5freplace_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5feval_5freplace_5fre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_eval_replace_re.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_eval_replace_re.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5feval_5freplace_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re.case_1
  store_step with CtorSpec.eo__40_40pair.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v4 h_v5 dropping h_a3 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_re.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by scalar_tac) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 dropping hinv2 s2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s3 1#u32 (-1) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v5 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a2 h_v2 h_v7 h_v8 dropping h_v5 h_v9 he_v10 hinv4 e_v10 s4 v5 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_extract s5 e_v11 (by rw [he_v11]; rfl) h_a0 h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a2 h_v2 h_v7 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  store_step with Store.apply_mk_rep s6 v7 v11 _ _ hinv6 h64 h_v7 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v11 h_v7 hinv6 s6 v11 v7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_a2 h_v2 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v13 a2 _ _ hinv8 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a0 h_v2 h_v12 dropping h_a2 h_v13 hinv8 s8 v13
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a0 h_v2 h_v12 h_v14 dropping hinv9 s9
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_len s10 e_v16 (by rw [he_v16]; rfl) h_a0 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a0 h_v2 h_v12 h_v14 h_v15 dropping he_v16 hinv10 e_v16 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_extract s11 e_v17 (by rw [he_v17]; rfl) h_a0 h_v2 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v12 h_v14 h_v15 dropping h_a0 h_v16 h_v2 he_v17 hinv11 e_v17 s11 v16 v2
  store_step with Store.apply_mk_rep s12 v15 v17 _ _ hinv12 h64 h_v15 h_v17 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v12 h_v14 dropping h_v15 h_v17 hinv12 s12 v15 v17
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s13 _ _ rfl hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v12 h_v14 h_v18 dropping hinv13 s13
  store_step with Store.apply_mk_rep s14 v18 v19 _ _ hinv14 h64 h_v18 h_v19 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v12 h_v14 dropping h_v18 h_v19 hinv14 s14 v18 v19
  store_step with Store.apply_mk_rep s15 v14 v20 _ _ hinv15 h64 h_v14 h_v20 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v12 dropping h_v14 h_v20 hinv15 s15 v14 v20
  store_step with Store.apply_mk_rep s16 v12 v21 _ _ hinv16 h64 h_v12 h_v21 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying dropping h_v12 h_v21 hinv16 s16 v12 v21
  case_done hinv17 hG with h_v22 in EoCases.__str_eval_replace_re.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_eval_replace_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5feval_5freplace_5fre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __str_eval_replace_re x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_eval_replace_re.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__str_eval_replace_re.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __str_eval_replace_re
  unfold EoCases.__str_eval_replace_re.case_0 EoCases.__str_eval_replace_re.case_1
  logos_eq

theorem body_eo__24str_5feval_5freplace_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24str_5feval_5freplace_5fre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_replace_re x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5feval_5freplace_5fre.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24str_5feval_5freplace_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24str_5feval_5freplace_5fre_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  case_step with case_1_eo__24str_5feval_5freplace_5fre_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 in EoCases.__str_eval_replace_re.case_0 EoCases.__str_eval_replace_re.case_1

theorem eo__24str_5feval_5freplace_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5feval_5freplace_5fre.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24str_5feval_5freplace_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5feval_5freplace_5fre s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__str_eval_replace_re x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5feval_5freplace_5fre_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_re_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_re_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_re_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_re_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5feval_5freplace_5fre_5fall_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_re_all_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_eq s2 e_v2 (by rw [he_v2]; rfl) h_a1 h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  have h_ite_v8 := (show if_0_eo__24str_5feval_5freplace_5fre_5fall_5frec s3 v2 a1 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5feval_5freplace_5fre_5fall_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v2 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 dropping h_v2 v2
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_3 h_v3)
    · ite_branch hbv_3
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_a1 dropping h_v2 v2
      store_step with Store.apply_rep s4 v4 a1 _ _ hinv4 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying dropping h_a1 h_v4 v4
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying h_v5 dropping hinv5 s5
      store_step with Store.apply_rep s6 v5 v6 _ _ hinv6 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s7, hinv7, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv6 s6 v5 v6
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_3 h_v7)
    · ite_branch hbv_3
      ite_stuck hinv3 hG with hx_3)
  store_step with h_ite_v8 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_a1 h_ite_v8 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v8 in EoCases.__str_eval_replace_re_all_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_1_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_re_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_re_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_re_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_re_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5feval_5freplace_5fre_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re_all_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re_all_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_re_all_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a4 v7 with h_a4 h_v7 using hinv2 else hinv2 hG in EoCases.__str_eval_replace_re_all_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_a4 h_v7 hinv2 s2 v7
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v9 hinv4 s4 v9
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s5 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 dropping hinv5 s5
  store_step with Store.apply_rep s6 v11 a2 _ _ hinv6 h64 h_v11 h_a2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 dropping h_v11 hinv6 s6 v11
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 dropping hinv7 s7
  store_step with CtorSpec.eo_re_2eall.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v13 v14 _ _ hinv9 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 dropping h_v13 h_v14 hinv9 s9 v13 v14
  store_step with CtorSpec.eo_str_2eto_5fre.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 h_v15 dropping hinv10 s10
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s11 _ _ rfl hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 h_v15 h_v16 dropping hinv11 s11
  store_step with Store.apply_rep s12 v16 v17 _ _ hinv12 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 h_v15 dropping h_v16 h_v17 hinv12 s12 v16 v17
  store_step with Store.apply_rep s13 v15 v18 _ _ hinv13 h64 h_v15 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 h_v12 dropping h_v15 h_v18 hinv13 s13 v15 v18
  store_step with Store.apply_rep s14 v12 v19 _ _ hinv14 h64 h_v12 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v10 dropping h_v12 h_v19 hinv14 s14 v12 v19
  store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s15 v10 v20 _ _ hinv15 h64 (hG.rem hrem) h_v10 h_v20 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v10 h_v20 hinv15 s15 v10 v20
  have h_ite_v28 := (show if_1_eo__24str_5feval_5freplace_5fre_5fall_5frec s16 v21 v5 v2 a2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5feval_5freplace_5fre_5fall_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s16
    rcases Store.boolean_value_term h_v21 with ⟨hx_22, hbv_22⟩ | ⟨hx_22, hbv_22⟩ | ⟨hx_22, hbv_22⟩
    · ite_branch hbv_22
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v21 v21
      store_step with Store.apply_rep s17 v22 v5 _ _ hinv17 h64 h_v22 h_v5 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v22 v22
      store_step with Store.apply_rep s18 v23 v2 _ _ hinv18 h64 h_v23 h_v2 (by ns_tac) (by ns_tac) as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v23 v23
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s19 0#u32 (0) (by scalar_tac) hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v24 dropping
      store_step with ih.eo__24str_5ffirst_5fmatch_5frec_5fsmallest s20 v24 a2 v25 _ _ _ hinv20 h64 (hG.rem hrem) h_v24 h_a2 h_v25 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v24 h_v25 v24 v25
      ite_done hinv21 hG with (eo_ite_true_rep _ hx_22 h_v26)
    · ite_branch hbv_22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s16 1#u32 (-1) (by scalar_tac) hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v21 v21
      ite_done hinv17 hG with (eo_ite_false_rep _ hx_22 h_v27)
    · ite_branch hbv_22
      ite_stuck hinv16 hG with hx_22)
  store_step with h_ite_v28 as ⟨v28, s17, hinv17, h_v28⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_ite_v28 h_v21 hinv16 s16 v21
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s17 1#u32 (-1) (by scalar_tac) hinv17 h64 as ⟨v29, s18, hinv18, h_v29⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v28 dropping hinv17 s17
  step as ⟨e_v30, he_v30⟩
  store_step with Store.builtin_spec_eq s18 e_v30 (by rw [he_v30]; rfl) h_v28 h_v29 hinv18 h64 as ⟨v30, s19, hinv19, h_v30⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v28 h_v29 he_v30 hinv18 e_v30 s18 v28 v29
  have h_ite_v65 := (show if_5_eo__24str_5feval_5freplace_5fre_5fall_5frec s19 v30 a1 v5 v2 a2 a3 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24str_5feval_5freplace_5fre_5fall_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s19
    rcases Store.boolean_value_term h_v30 with ⟨hx_31, hbv_31⟩ | ⟨hx_31, hbv_31⟩ | ⟨hx_31, hbv_31⟩
    · ite_branch hbv_31
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_concat s19 e_v31 (by rw [he_v31]; rfl) h_a1 h_v5 hinv19 h64 as ⟨v31, s20, hinv20, h_v31⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v30 he_v31 e_v31 v30
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by scalar_tac) hinv20 h64 as ⟨v32, s21, hinv21, h_v32⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v31 dropping
      store_step with ih.eo__24str_5feval_5freplace_5fre_5fall_5frec s21 v2 v31 a2 a3 v32 _ _ _ _ _ hinv21 h64 (hG.rem hrem) h_v2 h_v31 h_a2 h_a3 h_v32 as ⟨v33, s22, hinv22, h_v33⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v31 h_v32 v31 v32
      ite_done hinv22 hG with (eo_ite_true_rep _ hx_31 h_v33)
    · ite_branch hbv_31
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s19 hinv19 h64 as ⟨v34, s20, hinv20, h_v34⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v30 v30
      store_step with Store.apply_rep s20 v34 a1 _ _ hinv20 h64 h_v34 h_a1 (by ns_tac) (by ns_tac) as ⟨v35, s21, hinv21, h_v35⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 dropping h_a1 h_v34 v34
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v36, s22, hinv22, h_v36⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 dropping hinv21 s21
      store_step with Store.apply_rep s22 v36 a3 _ _ hinv22 h64 h_v36 h_a3 (by ns_tac) (by ns_tac) as ⟨v37, s23, hinv23, h_v37⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 dropping h_v36 hinv22 s22 v36
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s23 _ _ rfl hinv23 h64 as ⟨v38, s24, hinv24, h_v38⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 dropping hinv23 s23
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v39, s25, hinv25, h_v39⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 dropping hinv24 s24
      store_step with Store.apply_rep s25 v39 v5 _ _ hinv25 h64 h_v39 h_v5 (by ns_tac) (by ns_tac) as ⟨v40, s26, hinv26, h_v40⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 dropping h_v39 hinv25 s25 v39
      store_step with Store.apply_rep s26 v40 v2 _ _ hinv26 h64 h_v40 h_v2 (by ns_tac) (by ns_tac) as ⟨v41, s27, hinv27, h_v41⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 dropping h_v40 hinv26 s26 v40
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s27 hinv27 h64 as ⟨v42, s28, hinv28, h_v42⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 dropping hinv27 s27
      store_step with Store.apply_rep s28 v42 a2 _ _ hinv28 h64 h_v42 h_a2 (by ns_tac) (by ns_tac) as ⟨v43, s29, hinv29, h_v43⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 dropping h_v42 hinv28 s28 v42
      store_step with CtorSpec.eo_re_2e_2b_2b.constant s29 hinv29 h64 as ⟨v44, s30, hinv30, h_v44⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 dropping hinv29 s29
      store_step with CtorSpec.eo_re_2eall.constant s30 hinv30 h64 as ⟨v45, s31, hinv31, h_v45⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 h_v44 dropping hinv30 s30
      store_step with Store.apply_rep s31 v44 v45 _ _ hinv31 h64 h_v44 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s32, hinv32, h_v46⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 dropping h_v44 h_v45 hinv31 s31 v44 v45
      store_step with CtorSpec.eo_str_2eto_5fre.constant s32 hinv32 h64 as ⟨v47, s33, hinv33, h_v47⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 h_v46 dropping hinv32 s32
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s33 _ _ rfl hinv33 h64 as ⟨v48, s34, hinv34, h_v48⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 h_v46 h_v47 dropping hinv33 s33
      store_step with Store.apply_rep s34 v47 v48 _ _ hinv34 h64 h_v47 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s35, hinv35, h_v49⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 h_v46 dropping h_v47 h_v48 hinv34 s34 v47 v48
      store_step with Store.apply_rep s35 v46 v49 _ _ hinv35 h64 h_v46 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s36, hinv36, h_v50⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 h_v43 dropping h_v46 h_v49 hinv35 s35 v46 v49
      store_step with Store.apply_rep s36 v43 v50 _ _ hinv36 h64 h_v43 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s37, hinv37, h_v51⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 h_v41 dropping h_v43 h_v50 hinv36 s36 v43 v50
      store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s37 v41 v51 _ _ hinv37 h64 (hG.rem hrem) h_v41 h_v51 as ⟨v52, s38, hinv38, h_v52⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 dropping h_v41 h_v51 hinv37 s37 v41 v51
      have h_ite_v59 := (show if_2_eo__24str_5feval_5freplace_5fre_5fall_5frec s38 v52 v5 v2 a2 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_2_eo__24str_5feval_5freplace_5fre_5fall_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s38
        rcases Store.boolean_value_term h_v52 with ⟨hx_53, hbv_53⟩ | ⟨hx_53, hbv_53⟩ | ⟨hx_53, hbv_53⟩
        · ite_branch hbv_53
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v53, s39, hinv39, h_v53⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v35 h_v37 h_v38 dropping h_v52 v52
          store_step with Store.apply_rep s39 v53 v5 _ _ hinv39 h64 h_v53 h_v5 (by ns_tac) (by ns_tac) as ⟨v54, s40, hinv40, h_v54⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_v5 h_v53 v5 v53
          store_step with Store.apply_rep s40 v54 v2 _ _ hinv40 h64 h_v54 h_v2 (by ns_tac) (by ns_tac) as ⟨v55, s41, hinv41, h_v55⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_v54 v54
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by scalar_tac) hinv41 h64 as ⟨v56, s42, hinv42, h_v56⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 h_v55 dropping
          store_step with ih.eo__24str_5ffirst_5fmatch_5frec_5fsmallest s42 v55 a2 v56 _ _ _ hinv42 h64 (hG.rem hrem) h_v55 h_a2 h_v56 as ⟨v57, s43, hinv43, h_v57⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_v55 h_v56 v55 v56
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_53 h_v57)
        · ite_branch hbv_53
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s38 1#u32 (-1) (by scalar_tac) hinv38 h64 as ⟨v58, s39, hinv39, h_v58⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_v5 h_v52 v5 v52
          ite_done hinv39 hG with (eo_ite_false_rep _ hx_53 h_v58)
        · ite_branch hbv_53
          ite_stuck hinv38 hG with hx_53)
      store_step with h_ite_v59 as ⟨v59, s39, hinv39, h_v59⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_ite_v59 h_v5 h_v52 hinv38 s38 v5 v52
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s39 1#u32 (-1) (by scalar_tac) hinv39 h64 as ⟨v60, s40, hinv40, h_v60⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 h_v59 dropping hinv39 s39
      step as ⟨e_v61, he_v61⟩
      store_step with Store.builtin_spec_add s40 e_v61 (by rw [he_v61]; rfl) h_v59 h_v60 hinv40 h64 as ⟨v61, s41, hinv41, h_v61⟩ growing hG carrying h_a2 h_a3 h_v2 h_v35 h_v37 h_v38 dropping h_v59 h_v60 he_v61 hinv40 e_v61 s40 v59 v60
      store_step with ih.eo__24str_5feval_5freplace_5fre_5fall_5frec s41 v2 v38 a2 a3 v61 _ _ _ _ _ hinv41 h64 (hG.rem hrem) h_v2 h_v38 h_a2 h_a3 h_v61 as ⟨v62, s42, hinv42, h_v62⟩ growing hG carrying h_v35 h_v37 dropping h_a2 h_a3 h_v2 h_v38 h_v61 hinv41 s41 v2 v38 v61
      store_step with Store.apply_mk_rep s42 v37 v62 _ _ hinv42 h64 h_v37 h_v62 as ⟨v63, s43, hinv43, h_v63⟩ growing hG carrying h_v35 dropping h_v37 h_v62 hinv42 s42 v37 v62
      store_step with Store.apply_mk_rep s43 v35 v63 _ _ hinv43 h64 h_v35 h_v63 as ⟨v64, s44, hinv44, h_v64⟩ growing hG carrying dropping h_v35 h_v63 hinv43 s43 v35 v63
      ite_done hinv44 hG with (eo_ite_false_rep _ hx_31 h_v64)
    · ite_branch hbv_31
      ite_stuck hinv19 hG with hx_31)
  store_step with h_ite_v65 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying dropping h_a2 h_ite_v65 h_v2 h_v30 h_v5 hinv19 s19 v2 v30 v5
  case_done hinv20 hG with h_v65 in EoCases.__str_eval_replace_re_all_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_replace_re_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__str_eval_replace_re_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__str_eval_replace_re_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__str_eval_replace_re_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5feval_5freplace_5fre_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re_all_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_replace_re_all_rec.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_replace_re_all_rec.case_2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_add s2 e_v8 (by rw [he_v8]; rfl) h_a4 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 dropping h_a4 h_v7 he_v8 hinv2 e_v8 s2 v7
  case_again hinv3 hG with h_v2 h_a1 h_a2 h_a3 h_v8 in EoCases.__str_eval_replace_re_all_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_eval_replace_re_all_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5feval_5freplace_5fre_5fall_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_eval_replace_re_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__str_eval_replace_re_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__str_eval_replace_re_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __str_eval_replace_re_all_rec
  unfold EoCases.__str_eval_replace_re_all_rec.case_0 EoCases.__str_eval_replace_re_all_rec.case_1 EoCases.__str_eval_replace_re_all_rec.case_2
  logos_eq

theorem step_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    step_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          __str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 = __str_eval_replace_re_all_rec y0 y1 y2 y3 y4
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5feval_5freplace_5fre_5fall_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold step_eo__24str_5feval_5freplace_5fre_5fall_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv1 hG
  round_step with case_0_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  round_step with case_1_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  round_step with case_2_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec n ih s3 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2 in EoCases.__str_eval_replace_re_all_rec.case_0 EoCases.__str_eval_replace_re_all_rec.case_1 EoCases.__str_eval_replace_re_all_rec.case_2

theorem body_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 a4 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 → Represents.rep s a4 x_a4 →
      body_eo__24str_5feval_5freplace_5fre_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 hk hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold body_eo__24str_5feval_5freplace_5fre_5fall_5frec body_eo__24str_5feval_5freplace_5fre_5fall_5frec_loop
  step with step_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, u2, y2, u3, y3, u4, y4, hnext, hrep0, hrep1, hrep2, hrep3, hrep4, heq⟩ := hr
      simp only
      have hlen : next.length = 5 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      step as ⟨b2, hb2⟩
      obtain rfl : b2 = u2 := by simp [hb2, hnext]
      step as ⟨b3, hb3⟩
      obtain rfl : b3 = u3 := by simp [hb3, hnext]
      step as ⟨b4, hb4⟩
      obtain rfl : b4 = u4 := by simp [hb4, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 b2 b3 b4 s1 y0 y1 y2 y3 y4 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1  hrep2  hrep3  hrep4
      unfold body_eo__24str_5feval_5freplace_5fre_5fall_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5feval_5freplace_5fre_5fall_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5feval_5freplace_5fre_5fall_5frec.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24str_5feval_5freplace_5fre_5fall_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1086#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24str_5feval_5freplace_5fre_5fall_5frec s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__str_eval_replace_re_all_rec x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_1086 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      obtain rfl := Rep.functional hb4 (Represents.congr h_a4 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1086 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5feval_5freplace_5fre_5fall_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_str_in_re_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_eval_str_in_re_rec.case_0 x_a0 x_a1 = some (__str_eval_str_in_re_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__str_eval_str_in_re_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5feval_5fstr_5fin_5fre_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_eval_str_in_re_rec.case_0
  store_step with ih.eo__24re_5fnullable s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_eval_str_in_re_rec.case_0 using hn_a0 hn_a1

theorem case_1_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_str_in_re_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_eval_str_in_re_rec.case_1 x_a0 x_a1 = some (__str_eval_str_in_re_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__str_eval_str_in_re_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5feval_5fstr_5fin_5fre_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2enone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__str_eval_str_in_re_rec.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_eval_str_in_re_rec.case_1 using hn_a0 hn_a1

theorem case_2_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__str_eval_str_in_re_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__str_eval_str_in_re_rec.case_2 x_a0 x_a1 = some (__str_eval_str_in_re_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__str_eval_str_in_re_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5feval_5fstr_5fin_5fre_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_eval_str_in_re_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_eval_str_in_re_rec.case_2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_eval_str_in_re_rec.case_2
  store_step with ih.eo__24derivative s1 v5 a1 _ _ hinv1 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_a1 h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  case_again hinv2 hG with h_v2 h_v7 in EoCases.__str_eval_str_in_re_rec.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_eval_str_in_re_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5feval_5fstr_5fin_5fre_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_eval_str_in_re_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_eval_str_in_re_rec.case_0 x_a0 x_a1, EoCases.__str_eval_str_in_re_rec.case_1 x_a0 x_a1, EoCases.__str_eval_str_in_re_rec.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_eval_str_in_re_rec
  unfold EoCases.__str_eval_str_in_re_rec.case_0 EoCases.__str_eval_str_in_re_rec.case_1 EoCases.__str_eval_str_in_re_rec.case_2
  logos_eq

theorem step_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__str_eval_str_in_re_rec x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __str_eval_str_in_re_rec x_a0 x_a1 = __str_eval_str_in_re_rec y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5feval_5fstr_5fin_5fre_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24str_5feval_5fstr_5fin_5fre_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_step with case_2_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__str_eval_str_in_re_rec.case_0 EoCases.__str_eval_str_in_re_rec.case_1 EoCases.__str_eval_str_in_re_rec.case_2

theorem body_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_str_in_re_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24str_5feval_5fstr_5fin_5fre_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_eval_str_in_re_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24str_5feval_5fstr_5fin_5fre_5frec body_eo__24str_5feval_5fstr_5fin_5fre_5frec_loop
  step with step_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24str_5feval_5fstr_5fin_5fre_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24str_5feval_5fstr_5fin_5fre_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5feval_5fstr_5fin_5fre_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5feval_5fstr_5fin_5fre_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1087#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5feval_5fstr_5fin_5fre_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_eval_str_in_re_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1087 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1087 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5feval_5fstr_5fin_5fre_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5ffirst_5fmatch_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5ffirst_5fmatch_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_first_match_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_first_match_rec.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5ffirst_5fmatch_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_first_match_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_first_match_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_first_match_rec.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s4 v9 a2 _ _ hinv4 h64 (hG.rem hrem) h_v9 h_a2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v9 hinv4 s4 v9
  have h_ite_v23 := (show if_0_eo__24str_5ffirst_5fmatch_5frec s5 v10 a3 v5 v2 a1 a2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5ffirst_5fmatch_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with CtorSpec.eo__40_40pair.constant s5 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v10 v10
      store_step with Store.apply_rep s6 v11 a3 _ _ hinv6 h64 h_v11 h_a3 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v11 v11
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v12 dropping
      store_step with Store.apply_rep s8 v13 v5 _ _ hinv8 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v12 dropping h_v13 h_v5 v13 v5
      store_step with Store.apply_rep s9 v14 v2 _ _ hinv9 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v12 dropping h_v14 hinv9 s9 v14
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v12 h_v15 dropping hinv10 s10
      store_step with ih.eo__24str_5ffirst_5fmatch_5frec_5fsmallest s11 v15 a1 v16 _ _ _ hinv11 h64 (hG.rem hrem) h_v15 h_a1 h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v12 dropping h_v15 h_v16 hinv11 s11 v15 v16
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_add s12 e_v18 (by rw [he_v18]; rfl) h_a3 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v12 dropping h_v17 he_v18 hinv12 e_v18 s12 v17
      store_step with Store.apply_mk_rep s13 v12 v18 _ _ hinv13 h64 h_v12 h_v18 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 dropping h_v12 h_v18 hinv13 s13 v12 v18
      ite_done hinv14 hG with (eo_ite_true_rep _ hx_11 h_v19)
    · ite_branch hbv_11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 dropping h_v10 h_v5 v10 v5
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_add s6 e_v21 (by rw [he_v21]; rfl) h_a3 h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_a3 h_v20 he_v21 e_v21 v20
      store_step with ih.eo__24str_5ffirst_5fmatch_5frec s7 v2 a1 a2 v21 _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_a1 h_a2 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_a1 h_a2 h_v2 h_v21 hinv7 s7 v2 v21
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_11 h_v22)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v23 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_a2 h_ite_v23 h_v10 h_v2 h_v5 hinv5 s5 v10 v2 v5
  case_done hinv6 hG with h_v23 in EoCases.__str_first_match_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5ffirst_5fmatch_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5ffirst_5fmatch_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_first_match_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_first_match_rec.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5ffirst_5fmatch_5frec
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_first_match_rec.case_1
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_a0 h_v0 hinv1 s1 v0
  store_step with ih.eo__24str_5feval_5fstr_5fin_5fre_5frec s2 v1 a2 _ _ hinv2 h64 (hG.rem hrem) h_v1 h_a2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_a3 dropping h_a2 h_v1 hinv2 s2 v1
  have h_ite_v15 := (show if_1_eo__24str_5ffirst_5fmatch_5frec s3 v2 a3 a1 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5ffirst_5fmatch_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v2 with ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩ | ⟨hx_3, hbv_3⟩
    · ite_branch hbv_3
      store_step with CtorSpec.eo__40_40pair.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_a3 dropping h_v2 v2
      store_step with Store.apply_rep s4 v3 a3 _ _ hinv4 h64 h_v3 h_a3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_a3 dropping h_v3 v3
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 h_a3 h_v4 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_a3 h_v4 h_v5 dropping
      store_step with ih.eo__24str_5ffirst_5fmatch_5frec_5fsmallest s7 v5 a1 v6 _ _ _ hinv7 h64 (hG.rem hrem) h_v5 h_a1 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a3 h_v4 dropping h_a1 h_v5 h_v6 v5 v6
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_add s8 e_v8 (by rw [he_v8]; rfl) h_a3 h_v7 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 dropping h_a3 h_v7 he_v8 e_v8 v7
      store_step with Store.apply_mk_rep s9 v4 v8 _ _ hinv9 h64 h_v4 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v4 h_v8 hinv9 s9 v4 v8
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_3 h_v9)
    · ite_branch hbv_3
      store_step with CtorSpec.eo__40_40pair.constant s3 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying dropping h_v2 v2
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by scalar_tac) hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v10 dropping
      store_step with Store.apply_rep s5 v10 v11 _ _ hinv5 h64 h_v10 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying dropping h_v10 h_v11 hinv5 s5 v10 v11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by scalar_tac) hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v12 dropping hinv6 s6
      store_step with Store.apply_rep s7 v12 v13 _ _ hinv7 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv7 s7 v12 v13
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_3 h_v14)
    · ite_branch hbv_3
      ite_stuck hinv3 hG with hx_3)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v15 in EoCases.__str_first_match_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__str_first_match_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5ffirst_5fmatch_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __str_first_match_rec x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_first_match_rec.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__str_first_match_rec.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __str_first_match_rec
  unfold EoCases.__str_first_match_rec.case_0 EoCases.__str_first_match_rec.case_1
  logos_eq

theorem body_eo__24str_5ffirst_5fmatch_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24str_5ffirst_5fmatch_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_first_match_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5ffirst_5fmatch_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24str_5ffirst_5fmatch_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24str_5ffirst_5fmatch_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  case_step with case_1_eo__24str_5ffirst_5fmatch_5frec_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 in EoCases.__str_first_match_rec.case_0 EoCases.__str_first_match_rec.case_1

theorem eo__24str_5ffirst_5fmatch_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5ffirst_5fmatch_5frec.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24str_5ffirst_5fmatch_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1088#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24str_5ffirst_5fmatch_5frec s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__str_first_match_rec x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_1088 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1088 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5ffirst_5fmatch_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_first_match_rec_smallest.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_first_match_rec_smallest.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_first_match_rec_smallest.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_first_match_rec_smallest.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_first_match_rec_smallest.case_0
  store_step with ih.eo__24re_5fnullable s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  have h_ite_v12 := (show if_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s2 v7 a2 v5 a1 v2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      ite_done hinv2 hG with (eo_ite_true_rep _ hx_8 h_a2)
    · ite_branch hbv_8
      store_step with ih.eo__24derivative s2 v5 a1 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a2 h_v2 dropping h_a1 h_v5 h_v7 v5 v7
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a2 h_v2 h_v8 dropping
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_a2 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v8 dropping h_a2 h_v9 he_v10 hinv4 e_v10 s4 v9
      store_step with ih.eo__24str_5ffirst_5fmatch_5frec_5fsmallest s5 v2 v8 v10 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 h_v8 hinv5 s5 v10 v2 v8
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_8 h_v11)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v12 as ⟨v12, s3, hinv3, h_v12⟩ growing hG carrying dropping h_a1 h_ite_v12 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v12 in EoCases.__str_first_match_rec_smallest.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_first_match_rec_smallest.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_first_match_rec_smallest.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest
  have hG := Store.Grows.refl s
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s _ _ rfl hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_first_match_rec_smallest.case_1
  store_step with ih.eo__24re_5fnullable s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a2 h_v1 dropping hinv2 s2
  have h_req_v3 := (show requires_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s3 v1 v2 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v1 v2 with h_v1 h_v2 using hinv3 hG
    req_stuck h_v1 as hq_v1 using hinv3 hG
    req_done hinv3 hG with h_a2 using hq_v1)
  store_step with h_req_v3 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_req_v3 h_v1 h_v2 hinv3 s3 v1 v2
  case_done hinv4 hG with h_v3 in EoCases.__str_first_match_rec_smallest.case_1 using hn_a0 hn_a1 hn_a2

/-- logos's `__str_first_match_rec_smallest` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5ffirst_5fmatch_5frec_5fsmallest.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __str_first_match_rec_smallest x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_first_match_rec_smallest.case_0 x_a0 x_a1 x_a2, EoCases.__str_first_match_rec_smallest.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __str_first_match_rec_smallest
  unfold EoCases.__str_first_match_rec_smallest.case_0 EoCases.__str_first_match_rec_smallest.case_1
  logos_eq

theorem body_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_first_match_rec_smallest x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5ffirst_5fmatch_5frec_5fsmallest.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24str_5ffirst_5fmatch_5frec_5fsmallest
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__str_first_match_rec_smallest.case_0 EoCases.__str_first_match_rec_smallest.case_1

theorem eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5ffirst_5fmatch_5frec_5fsmallest.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24str_5ffirst_5fmatch_5frec_5fsmallest
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1089#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24str_5ffirst_5fmatch_5frec_5fsmallest s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__str_first_match_rec_smallest x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1089 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1089 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5ffirst_5fmatch_5frec_5fsmallest_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_0
  store_step with ih.eo__24str_5ffixed_5flen_5fre s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24str_5ffixed_5flen_5fre s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__str_fixed_len_re.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eallchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 1#u32 (1) (by scalar_tac) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__str_fixed_len_re.case_1 using hn_a0

theorem case_2_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_2
  store_step with CtorSpec.eo_re_2erange.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 1#u32 (1) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__str_fixed_len_re.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_3_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_3
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_len s1 e_v4 (by rw [he_v4]; rfl) h_v2 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 he_v4 hinv1 e_v4 s1 v1 v2 v3
  case_done hinv2 hG with h_v4 in EoCases.__str_fixed_len_re.case_3 using hn_a0 hn_v1 hn_v2

theorem case_4_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_4
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_4
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s2 e_v8 (by rw [he_v8]; rfl) h_v2 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  have h_ite_v14 := (show if_1_eo__24str_5ffixed_5flen_5fre s3 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24str_5ffixed_5flen_5fre
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with ih.eo__24str_5ffixed_5flen_5fre s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24str_5ffixed_5flen_5fre s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v5 dropping h_v2 h_v8 v2 v8
      store_step with ih.eo__24str_5ffixed_5flen_5fre s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v5 h_v10 dropping
      have h_req_v13 := (show requires_0_eo__24str_5ffixed_5flen_5fre s5 v10 v11 v5 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_0_eo__24str_5ffixed_5flen_5fre
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        req_same v10 v11 with h_v10 h_v11 using hinv5 hG
        req_stuck h_v10 as hq_v10 using hinv5 hG
        store_step with ih.eo__24str_5ffixed_5flen_5fre s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying dropping h_v10 h_v11 h_v5 hinv5 s5 v10 v11 v5
        req_done hinv6 hG with h_v12 using hq_v10)
      store_step with h_req_v13 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying dropping h_req_v13 h_v10 h_v11 h_v5 hinv5 s5 v10 v11 v5
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_9 h_v13)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v14 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying dropping h_ite_v14 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v14 in EoCases.__str_fixed_len_re.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_5_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_fixed_len_re.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_fixed_len_re.case_5
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_fixed_len_re.case_5
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s2 e_v8 (by rw [he_v8]; rfl) h_v2 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  have h_ite_v14 := (show if_3_eo__24str_5ffixed_5flen_5fre s3 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24str_5ffixed_5flen_5fre
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with ih.eo__24str_5ffixed_5flen_5fre s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24str_5ffixed_5flen_5fre s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v5 dropping h_v2 h_v8 v2 v8
      store_step with ih.eo__24str_5ffixed_5flen_5fre s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v5 h_v10 dropping
      have h_req_v13 := (show requires_2_eo__24str_5ffixed_5flen_5fre s5 v10 v11 v5 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_2_eo__24str_5ffixed_5flen_5fre
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        req_same v10 v11 with h_v10 h_v11 using hinv5 hG
        req_stuck h_v10 as hq_v10 using hinv5 hG
        store_step with ih.eo__24str_5ffixed_5flen_5fre s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying dropping h_v10 h_v11 h_v5 hinv5 s5 v10 v11 v5
        req_done hinv6 hG with h_v12 using hq_v10)
      store_step with h_req_v13 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying dropping h_req_v13 h_v10 h_v11 h_v5 hinv5 s5 v10 v11 v5
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_9 h_v13)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v14 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying dropping h_ite_v14 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v14 in EoCases.__str_fixed_len_re.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem cases_0_0_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_0 x_a0 = none ∧ EoCases.__str_fixed_len_re.case_1 x_a0 = none ∧ EoCases.__str_fixed_len_re.case_2 x_a0 = none ∧ EoCases.__str_fixed_len_re.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24str_5ffixed_5flen_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] = [] ++ [EoCases.__str_fixed_len_re.case_0 x_a0] ++ [EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24str_5ffixed_5flen_5fre_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] = [EoCases.__str_fixed_len_re.case_0 x_a0] ++ [EoCases.__str_fixed_len_re.case_1 x_a0] ++ [EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24str_5ffixed_5flen_5fre_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] = [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0] ++ [EoCases.__str_fixed_len_re.case_2 x_a0] ++ [EoCases.__str_fixed_len_re.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24str_5ffixed_5flen_5fre_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] = [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0] ++ [EoCases.__str_fixed_len_re.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_fixed_len_re.case_4 x_a0 = none ∧ EoCases.__str_fixed_len_re.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24str_5ffixed_5flen_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] = [] ++ [EoCases.__str_fixed_len_re.case_4 x_a0] ++ [EoCases.__str_fixed_len_re.case_5 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_step with case_5_eo__24str_5ffixed_5flen_5fre_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] = [EoCases.__str_fixed_len_re.case_4 x_a0] ++ [EoCases.__str_fixed_len_re.case_5 x_a0] ++ [] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_4
  group_none hinv2 hG with ⟨hl_4, hl_5⟩

/-- logos's `__str_fixed_len_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5ffixed_5flen_5fre.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_fixed_len_re x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0, EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_fixed_len_re
  unfold EoCases.__str_fixed_len_re.case_0 EoCases.__str_fixed_len_re.case_1 EoCases.__str_fixed_len_re.case_2 EoCases.__str_fixed_len_re.case_3 EoCases.__str_fixed_len_re.case_4 EoCases.__str_fixed_len_re.case_5
  logos_eq

theorem body_eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5ffixed_5flen_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_fixed_len_re x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5ffixed_5flen_5fre.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5ffixed_5flen_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24str_5ffixed_5flen_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0, EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] = [] ++ [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] ++ [EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  body_group_step with cases_0_1_eo__24str_5ffixed_5flen_5fre_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0, EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] = [EoCases.__str_fixed_len_re.case_0 x_a0, EoCases.__str_fixed_len_re.case_1 x_a0, EoCases.__str_fixed_len_re.case_2 x_a0, EoCases.__str_fixed_len_re.case_3 x_a0] ++ [EoCases.__str_fixed_len_re.case_4 x_a0, EoCases.__str_fixed_len_re.case_5 x_a0] ++ [] from rfl)
    otherwise ⟨hl_4, hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 in EoCases.__str_fixed_len_re.case_0 EoCases.__str_fixed_len_re.case_1 EoCases.__str_fixed_len_re.case_2 EoCases.__str_fixed_len_re.case_3 EoCases.__str_fixed_len_re.case_4 EoCases.__str_fixed_len_re.case_5

theorem eo__24str_5ffixed_5flen_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5ffixed_5flen_5fre.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5ffixed_5flen_5fre
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1090#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5ffixed_5flen_5fre s1 a0) (fun s' t => Represents.rep s' t (__str_fixed_len_re x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1090 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1090 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5ffixed_5flen_5fre_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fflatten s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_flatten.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_flatten.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fflatten
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_flatten.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_flatten.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_flatten.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__str_flatten.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__str_flatten.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__str_flatten.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping hinv3 s3
  store_step with Store.apply_rep s4 v15 v12 _ _ hinv4 h64 h_v15 h_v12 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v14 dropping h_v12 h_v15 hinv4 s4 v12 v15
  store_step with Store.apply_rep s5 v16 v9 _ _ hinv5 h64 h_v16 h_v9 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v14 dropping h_v16 h_v9 hinv5 s5 v16 v9
  store_step with ih.eo__24str_5fflatten s6 v17 _ hinv6 h64 (hG.rem hrem) h_v17 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v14 dropping h_v17 hinv6 s6 v17
  store_step with ih.eo__24str_5fflatten s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 h_v18 dropping h_v2 hinv7 s7 v2
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v18 h_v19 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v18 h_v19 he_v20 hinv8 e_v20 s8 v14 v18 v19
  case_done hinv9 hG with h_v20 in EoCases.__str_flatten.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_1_eo__24str_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fflatten s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_flatten.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_flatten.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fflatten
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_flatten.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_flatten.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_flatten.case_1
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_str s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v26 := (show if_2_eo__24str_5fflatten s2 v7 v5 v2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24str_5fflatten
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_len s3 e_v9 (by rw [he_v9]; rfl) h_v5 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping he_v9 e_v9
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_is_neg s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 he_v10 e_v10 v9
      store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping
      have h_req_v18 := (show requires_1_eo__24str_5fflatten s6 v10 v11 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_1_eo__24str_5fflatten
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        req_same v10 v11 with h_v10 h_v11 using hinv6 hG
        req_stuck h_v10 as hq_v10 using hinv6 hG
        store_step with CtorSpec.eo__40_40TypedList_2econs.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 v10 v11
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping hinv7 s7
        step as ⟨e_v14, he_v14⟩
        store_step with Store.builtin_spec_len s8 e_v14 (by rw [he_v14]; rfl) h_v5 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 h_v13 dropping he_v14 hinv8 e_v14 s8
        step as ⟨e_v15, he_v15⟩
        store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v15 (by rw [he_v15]; rfl) h_v12 h_v13 h_v14 hinv9 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 h_v13 h_v14 he_v15 hinv9 e_v15 s9 v12 v13 v14
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v15 dropping hinv10 s10
        store_step with ih.eo__24iota_5frec s11 v15 v16 _ _ hinv11 h64 (hG.rem hrem) h_v15 h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 h_v16 hinv11 s11 v15 v16
        req_done hinv12 hG with h_v17 using hq_v10)
      store_step with h_req_v18 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_req_v18 h_v10 h_v11 v10 v11
      store_step with ih.eo__24str_5fflatten_5fword_5frec s13 v18 v5 _ _ hinv13 h64 (hG.rem hrem) h_v18 h_v5 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v18 hinv13 s13 v18
      store_step with ih.eo__24str_5fflatten s14 v2 _ hinv14 h64 (hG.rem hrem) h_v2 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping hinv14 s14
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s15 e_v21 (by rw [he_v21]; rfl) h_v8 h_v19 h_v20 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v19 h_v20 h_v8 he_v21 hinv15 e_v21 s15 v19 v20 v8
      ite_done hinv16 hG with (eo_ite_true_rep _ hx_8 h_v21)
    · ite_branch hbv_8
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      store_step with Store.apply_rep s3 v22 v5 _ _ hinv3 h64 h_v22 h_v5 (by ns_tac) (by ns_tac) as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_v2 dropping h_v22 h_v5 v22 v5
      store_step with ih.eo__24str_5fflatten s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_v23 dropping h_v2 hinv4 s4 v2
      store_step with Store.apply_mk_rep s5 v23 v24 _ _ hinv5 h64 h_v23 h_v24 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying dropping h_v23 h_v24 hinv5 s5 v23 v24
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_8 h_v25)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v26 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying dropping h_ite_v26 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v26 in EoCases.__str_flatten.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24str_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24str_5fflatten s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_flatten.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_flatten.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24str_5fflatten
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftypeof s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24seq_5fempty s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 hinv1 s1 v0
  have h_req_v2 := (show requires_3_eo__24str_5fflatten s2 a0 v1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_3_eo__24str_5fflatten
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same a0 v1 with h_a0 h_v1 using hinv2 hG
    req_stuck h_a0 as hq_a0 using hinv2 hG
    req_done hinv2 hG with h_a0 using hq_a0)
  store_step with h_req_v2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a0 h_req_v2 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__str_flatten.case_2 using hn_a0

/-- logos's `__str_flatten` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fflatten.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_flatten x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_flatten.case_0 x_a0, EoCases.__str_flatten.case_1 x_a0, EoCases.__str_flatten.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_flatten
  unfold EoCases.__str_flatten.case_0 EoCases.__str_flatten.case_1 EoCases.__str_flatten.case_2
  logos_eq

theorem body_eo__24str_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5fflatten s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_flatten x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fflatten.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5fflatten
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24str_5fflatten_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24str_5fflatten_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with case_2_eo__24str_5fflatten_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hc0 hc1 hc2 in EoCases.__str_flatten.case_0 EoCases.__str_flatten.case_1 EoCases.__str_flatten.case_2

theorem eo__24str_5fflatten_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fflatten.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5fflatten
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1091#u32 _ [a0] rfl
    (fun s1 => body_eo__24str_5fflatten s1 a0) (fun s' t => Represents.rep s' t (__str_flatten x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1091 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1091 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fflatten_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24str_5fflatten_5fword_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fflatten_5fword_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_flatten_word_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_flatten_word_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fflatten_5fword_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_flatten_word_rec.case_0
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_flatten_word_rec.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__str_flatten_word_rec.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__str_flatten_word_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

theorem case_1_eo__24str_5fflatten_5fword_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fflatten_5fword_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_flatten_word_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_flatten_word_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fflatten_5fword_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_flatten_word_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__str_flatten_word_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__str_flatten_word_rec.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_extract s2 e_v8 (by rw [he_v8]; rfl) h_a1 h_v5 h_v5 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v5 he_v8 hinv2 e_v8 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with ih.eo__24str_5fflatten_5fword_5frec s4 v2 a1 _ _ hinv4 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping h_a1 h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv5 s5 v10 v9
  case_done hinv6 hG with h_v11 in EoCases.__str_flatten_word_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__str_flatten_word_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fflatten_5fword_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_flatten_word_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_flatten_word_rec.case_0 x_a0 x_a1, EoCases.__str_flatten_word_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_flatten_word_rec
  unfold EoCases.__str_flatten_word_rec.case_0 EoCases.__str_flatten_word_rec.case_1
  logos_eq

theorem body_eo__24str_5fflatten_5fword_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fflatten_5fword_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_flatten_word_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fflatten_5fword_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fflatten_5fword_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fflatten_5fword_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fflatten_5fword_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_flatten_word_rec.case_0 EoCases.__str_flatten_word_rec.case_1

theorem eo__24str_5fflatten_5fword_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fflatten_5fword_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fflatten_5fword_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1092#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24str_5fflatten_5fword_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__str_flatten_word_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_1092 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1092 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fflatten_5fword_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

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
  store_step with Store.literal_int_u32_spec s 0#u32 (0) (by scalar_tac) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 dropping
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
  store_step with Store.literal_int_u32_spec s1 10#u32 (10) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_int_div s2 e_v8 (by rw [he_v8]; rfl) h_a1 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 48#u32 (48) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 dropping hinv3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 10#u32 (10) (by scalar_tac) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 h_v9 dropping hinv4 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_int_mod s5 e_v11 (by rw [he_v11]; rfl) h_a1 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a2 h_v2 h_v8 h_v9 dropping h_a1 h_v10 he_v11 hinv5 e_v11 s5 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v11 h_v9 he_v12 hinv6 e_v12 s6 v11 v9
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_to_str s7 e_v13 (by rw [he_v13]; rfl) h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a2 h_v2 h_v8 dropping h_v12 he_v13 hinv7 e_v13 s7 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_concat s8 e_v14 (by rw [he_v14]; rfl) h_v13 h_a2 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v8 dropping h_a2 h_v13 he_v14 hinv8 e_v14 s8 v13
  case_again hinv9 hG with h_v2 h_v8 h_v14 in EoCases.__str_from_int_eval_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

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
  round_step with case_1_eo__24str_5ffrom_5fint_5feval_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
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
  round_step with case_0_eo__24str_5fis_5fcompatible_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24str_5fis_5fcompatible_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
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
  case_step with case_0_eo__24str_5fis_5fempty_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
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
  round_step with case_0_eo__24str_5fis_5fmultiset_5fsubset_5fstrict_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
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

end pathos_compiled_checker
