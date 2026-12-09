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

theorem case_0_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct_lit Store.destruct_boolean_spec s a0 h_a0 hinv h64 as ⟨v1, x_v1, h_v1⟩ storing ⟨s1, hinv1⟩ growing hG carrying in EoCases.__eo_to_smt.case_0
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBoolean.construct s1 e_v2 (by rw [he_v2]; rfl) h_v1 hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying dropping h_a0 h_v1 he_v2 hinv1 e_v2 s1 v1
  case_done hinv2 hG with h_v2 in EoCases.__eo_to_smt.case_0 using

/-- Case 0 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_0_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fto_5fsmt s a0 = case_0_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_0_eo__24eo_5fto_5fsmt case_0_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_1_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct_lit Store.destruct_numeral_spec s a0 h_a0 hinv h64 as ⟨v1, x_v1, h_v1⟩ storing ⟨s1, hinv1⟩ growing hG carrying in EoCases.__eo_to_smt.case_1
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eNumeral.construct s1 e_v2 (by rw [he_v2]; rfl) h_v1 hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying dropping h_a0 h_v1 he_v2 hinv1 e_v2 s1 v1
  case_done hinv2 hG with h_v2 in EoCases.__eo_to_smt.case_1 using

/-- Case 1 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_1_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_1_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_1_eo__24eo_5fto_5fsmt s a0 = case_1_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_1_eo__24eo_5fto_5fsmt case_1_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_1_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_2_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_2_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct_lit Store.destruct_rational_spec s a0 h_a0 hinv h64 as ⟨v1, x_v1, h_v1⟩ storing ⟨s1, hinv1⟩ growing hG carrying in EoCases.__eo_to_smt.case_2
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eRational.construct s1 e_v2 (by rw [he_v2]; rfl) h_v1 hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying dropping h_a0 h_v1 he_v2 hinv1 e_v2 s1 v1
  case_done hinv2 hG with h_v2 in EoCases.__eo_to_smt.case_2 using

/-- Case 2 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_2_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_2_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_2_eo__24eo_5fto_5fsmt s a0 = case_2_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_2_eo__24eo_5fto_5fsmt case_2_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_2_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_3_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_3_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct_lit Store.destruct_string_spec s a0 h_a0 hinv h64 as ⟨v1, x_v1, h_v1⟩ storing ⟨s1, hinv1⟩ growing hG carrying in EoCases.__eo_to_smt.case_3
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eString.construct s1 e_v2 (by rw [he_v2]; rfl) h_v1 hinv1 h64 as ⟨v2, s2, hinv2, h_v2⟩ growing hG carrying dropping h_a0 h_v1 he_v2 hinv1 e_v2 s1 v1
  case_done hinv2 hG with h_v2 in EoCases.__eo_to_smt.case_3 using

/-- Case 3 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_3_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_3_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_3_eo__24eo_5fto_5fsmt s a0 = case_3_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_3_eo__24eo_5fto_5fsmt case_3_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_3_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_4_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_4_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct_lit2 Store.destruct_binary_spec s a0 h_a0 hinv h64 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ storing ⟨s1, hinv1⟩ growing hG carrying in EoCases.__eo_to_smt.case_4
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s1 e_v3 (by rw [he_v3]; rfl) h_v1 h_v2 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 he_v3 hinv1 e_v3 s1 v1 v2
  case_done hinv2 hG with h_v3 in EoCases.__eo_to_smt.case_4 using

/-- Case 4 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_4_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_4_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_4_eo__24eo_5fto_5fsmt s a0 = case_4_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_4_eo__24eo_5fto_5fsmt case_4_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_4_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_5_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_5_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fVar.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_to_smt.case_5
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__24emb_5fVar.fields_ne_stuck hinv h_a0
  pat_destruct_lit Store.destruct_string_spec s v1 h_v1 hinv h64 as ⟨v4, x_v4, h_v4⟩ storing ⟨s1, hinv1⟩ growing hG carrying h_v2 in EoCases.__eo_to_smt.case_5
  store_step with ih.eo__24eo_5fto_5fsmt_5ftype s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 hinv1 s1 v1 v2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eVar.construct s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  case_done hinv3 hG with h_v6 in EoCases.__eo_to_smt.case_5 using hn_v1 hn_v2

/-- Case 5 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_5_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_5_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_5_eo__24eo_5fto_5fsmt s a0 = case_5_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_5_eo__24eo_5fto_5fsmt case_5_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_5_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_6_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_6_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fDtCons.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__eo_to_smt.case_6
  store_step with ih.eo__24eo_5fto_5fsmt_5freserved_5fdatatype_5fname s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v1 h_v2 h_v3 dropping h_a0
  have h_ite_v8 := (show if_0_eo__24eo_5fto_5fsmt s1 v4 v2 v1 v3 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5fto_5fsmt
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5fsm_2eNone.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v1 h_v2 h_v3 dropping h_v4 v4
      ite_done hinv2 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with ih.eo__24eo_5fto_5fsmt_5fdatatype_5fdecl s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v1 h_v3 dropping h_v2 h_v4 hinv1 s1 v2 v4
      step as ⟨e_v7, he_v7⟩
      store_step with CtorSpec.eo__24emb_5fsm_2eDtCons.construct s2 e_v7 (by rw [he_v7]; rfl) h_v1 h_v6 h_v3 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v1 h_v3 h_v6 he_v7 e_v7 v1 v3 v6
      ite_done hinv3 hG with (native_ite_false_rep _ hx_5 h_v7))
  store_step with h_ite_v8 as ⟨v8, s2, hinv2, h_v8⟩ growing hG carrying dropping h_ite_v8 h_v1 h_v2 h_v3 h_v4 hinv1 s1 v1 v2 v3 v4
  case_done hinv2 hG with h_v8 in EoCases.__eo_to_smt.case_6 using

/-- Case 6 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_6_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_6_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_6_eo__24eo_5fto_5fsmt s a0 = case_6_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_6_eo__24eo_5fto_5fsmt case_6_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_6_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_7_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_7_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fDtSel.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_7
  store_step with ih.eo__24eo_5fto_5fsmt_5freserved_5fdatatype_5fname s v1 _ hinv h64 hrem h_v1 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v1 h_v2 h_v3 h_v4 dropping h_a0
  have h_ite_v9 := (show if_1_eo__24eo_5fto_5fsmt s1 v5 v2 v1 v3 v4 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eo_5fto_5fsmt
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5fsm_2eNone.constant s1 hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v1 h_v2 h_v3 h_v4 dropping h_v5 v5
      ite_done hinv2 hG with (native_ite_true_rep _ hx_6 h_v6)
    · ite_branch hbv_6
      store_step with ih.eo__24eo_5fto_5fsmt_5fdatatype_5fdecl s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v1 h_v3 h_v4 dropping h_v2 h_v5 hinv1 s1 v2 v5
      step as ⟨e_v8, he_v8⟩
      store_step with CtorSpec.eo__24emb_5fsm_2eDtSel.construct s2 e_v8 (by rw [he_v8]; rfl) h_v1 h_v7 h_v3 h_v4 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v1 h_v3 h_v4 h_v7 he_v8 e_v8 v1 v3 v4 v7
      ite_done hinv3 hG with (native_ite_false_rep _ hx_6 h_v8))
  store_step with h_ite_v9 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying dropping h_ite_v9 h_v1 h_v2 h_v3 h_v4 h_v5 hinv1 s1 v1 v2 v3 v4 v5
  case_done hinv2 hG with h_v9 in EoCases.__eo_to_smt.case_7 using

/-- Case 7 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_7_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_7_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_7_eo__24eo_5fto_5fsmt s a0 = case_7_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_7_eo__24eo_5fto_5fsmt case_7_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_7_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_8_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_8_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fUConst.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_to_smt.case_8
  step as ⟨e_v3, he_v3⟩
  store_step with Store.native_spec_uconst_id s e_v3 (by rw [he_v3]; rfl) h_v1 hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 he_v3 e_v3 v1
  rw [← Bridge.native_uconst_id] at h_v3
  store_step with ih.eo__24eo_5fto_5fsmt_5ftype s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eUConst.construct s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_8 using

/-- Case 8 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_8_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_8_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_8_eo__24eo_5fto_5fsmt s a0 = case_8_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_8_eo__24eo_5fto_5fsmt case_8_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_8_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_9_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_9_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_9
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_9
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_9
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eite.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_9 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 9 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_9_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_9_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_9_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_9
  · simp only [ite_true]
    exact case_9_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_10_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_10_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_10
  store_step with CtorSpec.eo_not.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_10
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2enot.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_10 using hn_v1 hn_v2

/-- Case 10 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_10_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_10_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_10_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_not as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_10
  · simp only [ite_true]
    exact case_10_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_11_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_11_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_11
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_11
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_11
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_11 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 11 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_11_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_11_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_11_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_or as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_11
  · simp only [ite_true]
    exact case_11_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_12_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_12_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_12
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_12
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_12
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eand.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_12 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 12 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_12_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_12_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_12_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_and as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_12
  · simp only [ite_true]
    exact case_12_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_13_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_13_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_13
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_13
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_13
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3d_3e.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_13 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 13 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_13_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_13_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_13_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d_3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.imp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_13
  · simp only [ite_true]
    exact case_13_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_14_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_14_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_14
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_14
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_14
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2exor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_14 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 14 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_14_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_14_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_14_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_14
  · simp only [ite_true]
    exact case_14_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_15_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_15_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_15
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_15
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_15
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3d.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_15 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 15 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_15_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_15_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_15_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_15
  · simp only [ite_true]
    exact case_15_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_16_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_16_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_16 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_16 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_16_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_16
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_16
  store_step with CtorSpec.eo_lambda.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_16
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_to_smt.case_16
  store_step with CtorSpec.eo__24emb_5fsm_2eNone.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv2 s2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__eo_to_smt.case_16 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 16 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_16_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_16_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_16 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_16 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_16_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_lambda as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.lambda) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_16
  · simp only [ite_true]
    exact case_16_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_17_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_17_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_17 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_17 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_17_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_17
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_17
  store_step with CtorSpec.eo_lambda.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_17
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  store_step with ih.eo__24eo_5fto_5fsmt_5flambda_5fcurry s2 v5 v7 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv2 s2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__eo_to_smt.case_17 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 17 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_17_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_17_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_17 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_17 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_17_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_lambda as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.lambda) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_17
  · simp only [ite_true]
    exact case_17_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_18_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_18_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_18 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_18 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_18_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_18
  store_step with CtorSpec.eo_distinct.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_18
  store_step with ih.eo__24eo_5fto_5fsmt_5ftyped_5flist_5felem_5ftype s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s3 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 he_v6 hinv3 e_v6 s3 v4 v5
  have h_ite_v9 := (show if_2_eo__24eo_5fto_5fsmt s4 v6 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24eo_5fto_5fsmt
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5fsm_2eNone.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 v6
      ite_done hinv5 hG with (native_ite_true_rep _ hx_7 h_v7)
    · ite_branch hbv_7
      store_step with ih.eo__24eo_5fto_5fsmt_5fdistinct s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_v2 h_v6 hinv4 s4 v2 v6
      ite_done hinv5 hG with (native_ite_false_rep _ hx_7 h_v8))
  store_step with h_ite_v9 as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying dropping h_ite_v9 h_v2 h_v6 hinv4 s4 v2 v6
  case_done hinv5 hG with h_v9 in EoCases.__eo_to_smt.case_18 using hn_v1 hn_v2

/-- Case 18 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_18_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_18_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_18 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_18 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_18_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_distinct as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.distinct) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_18
  · simp only [ite_true]
    exact case_18_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_19_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_19_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_19 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_19_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_19
  store_step with CtorSpec.eo__40purify.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_19
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_40purify.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_19 using hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 19 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_19_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_19_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_19 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_19_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40purify as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_purify) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_19
  · simp only [ite_true]
    exact case_19_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_20_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_20_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_20 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_20 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_20_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_20
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_20
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_20
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_2b.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_20 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 20 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_20_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_20_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_20 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_20 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_20_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.plus) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_20
  · simp only [ite_true]
    exact case_20_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_21_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_21_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_21 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_21 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_21_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_21
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_21
  store_step with CtorSpec.eo__2d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_21
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_2d.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_21 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 21 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_21_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_21_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_21 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_21 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_21_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_21
  · simp only [ite_true]
    exact case_21_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_22_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_22_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_22 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_22 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_22_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_22
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_22
  store_step with CtorSpec.eo__2a.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_22
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_2a.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_22 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 22 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_22_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_22_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_22 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_22 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_22_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mult) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_22
  · simp only [ite_true]
    exact case_22_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_23_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_23_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_23 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_23_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_23
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_23
  store_step with CtorSpec.eo__3c.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_23
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3c.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_23 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 23 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_23_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_23_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_23 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_23_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.lt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_23
  · simp only [ite_true]
    exact case_23_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_24_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_24_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_24 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_24 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_24_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_24
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_24
  store_step with CtorSpec.eo__3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_24
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3c_3d.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_24 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 24 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_24_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_24_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_24 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_24 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_24_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_24
  · simp only [ite_true]
    exact case_24_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_25_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_25_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_25 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_25 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_25_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_25
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_25
  store_step with CtorSpec.eo__3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_25
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3e.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_25 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 25 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_25_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_25_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_25 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_25 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_25_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.gt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_25
  · simp only [ite_true]
    exact case_25_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_26_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_26_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_26 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_26_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_26
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_26
  store_step with CtorSpec.eo__3e_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_26
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3e_3d.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_26 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 26 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_26_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_26_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_26 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_26_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.geq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_26
  · simp only [ite_true]
    exact case_26_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_27_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_27_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_27 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_27 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_27_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_27
  store_step with CtorSpec.eo_to_5freal.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_27
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eto_5freal.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_27 using hn_v1 hn_v2

/-- Case 27 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_27_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_27_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_27 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_27 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_27_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5freal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_real) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_27
  · simp only [ite_true]
    exact case_27_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_28_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_28_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_28 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_28 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_28_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_28
  store_step with CtorSpec.eo_to_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_28
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eto_5fint.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_28 using hn_v1 hn_v2

/-- Case 28 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_28_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_28_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_28 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_28 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_28_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_28
  · simp only [ite_true]
    exact case_28_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_29_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_29_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_29 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_29 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_29_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_29
  store_step with CtorSpec.eo_is_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_29
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eis_5fint.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_29 using hn_v1 hn_v2

/-- Case 29 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_29_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_29_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_29 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_29 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_29_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_is_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.is_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_29
  · simp only [ite_true]
    exact case_29_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_30_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_30_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_30 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_30 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_30_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_30
  store_step with CtorSpec.eo_abs.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_30
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eabs.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_30 using hn_v1 hn_v2

/-- Case 30 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_30_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_30_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_30 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_30 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_30_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_abs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.abs) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_30
  · simp only [ite_true]
    exact case_30_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_31_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_31_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_31 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_31_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_31
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_31
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2euneg.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_31 using hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 31 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_31_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_31_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_31 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_31_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__24eoo_5f_2d_2e2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.__eoo_neg_2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_31
  · simp only [ite_true]
    exact case_31_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_32_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_32_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_32 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_32 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_32_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_32
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_32
  store_step with CtorSpec.eo_div.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_32
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ediv.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_32 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 32 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_32_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_32_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_32 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_32 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_32_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_div as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.div) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_32
  · simp only [ite_true]
    exact case_32_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_33_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_33_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_33 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_33 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_33_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_33
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_33
  store_step with CtorSpec.eo_mod.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_33
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2emod.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_33 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 33 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_33_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_33_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_33 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_33 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_33_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_mod as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mod) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_33
  · simp only [ite_true]
    exact case_33_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_34_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_34_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_34 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_34 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_34_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_34
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_34
  store_step with CtorSpec.eo_divisible.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_34
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2edivisible.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_34 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 34 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_34_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_34_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_34 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_34 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_34_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_divisible as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.divisible) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_34
  · simp only [ite_true]
    exact case_34_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_35_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_35_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_35 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_35 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_35_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_35
  store_step with CtorSpec.eo_int_2epow2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_35
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eint_2epow2.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_35 using hn_v1 hn_v2

/-- Case 35 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_35_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_35_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_35 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_35 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_35_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2epow2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_pow2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_35
  · simp only [ite_true]
    exact case_35_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_36_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_36_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_36 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_36 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_36_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_36
  store_step with CtorSpec.eo_int_2elog2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_36
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eint_2elog2.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_36 using hn_v1 hn_v2

/-- Case 36 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_36_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_36_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_36 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_36 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_36_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2elog2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_log2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_36
  · simp only [ite_true]
    exact case_36_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_37_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_37_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_37 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_37 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_37_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_37
  store_step with CtorSpec.eo_int_2eispow2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_37
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eNumeral.construct s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3e_3d.construct s4 e_v7 (by rw [he_v7]; rfl) h_v4 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v6 he_v7 hinv4 e_v7 s4 v4 v6
  store_step with ih.eo__24eo_5fto_5fsmt s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v7 dropping hinv5 s5
  store_step with ih.eo__24eo_5fto_5fsmt s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_v2 hinv6 s6 v2
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eint_2elog2.construct s7 e_v10 (by rw [he_v10]; rfl) h_v9 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v7 h_v8 dropping h_v9 he_v10 hinv7 e_v10 s7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eint_2epow2.construct s8 e_v11 (by rw [he_v11]; rfl) h_v10 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v7 h_v8 dropping h_v10 he_v11 hinv8 e_v11 s8 v10
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3d.construct s9 e_v12 (by rw [he_v12]; rfl) h_v8 h_v11 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v7 dropping h_v11 h_v8 he_v12 hinv9 e_v12 s9 v11 v8
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eand.construct s10 e_v13 (by rw [he_v13]; rfl) h_v7 h_v12 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying dropping h_v12 h_v7 he_v13 hinv10 e_v13 s10 v12 v7
  case_done hinv11 hG with h_v13 in EoCases.__eo_to_smt.case_37 using hn_v1 hn_v2

/-- Case 37 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_37_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_37_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_37 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_37 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_37_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2eispow2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_ispow2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_37
  · simp only [ite_true]
    exact case_37_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_38_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_38_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_38 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_38 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_38_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_38
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_38
  store_step with CtorSpec.eo_div_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_38
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ediv_5ftotal.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_38 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 38 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_38_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_38_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_38 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_38 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_38_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_div_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.div_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_38
  · simp only [ite_true]
    exact case_38_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_39_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_39_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_39 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_39_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_39
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_39
  store_step with CtorSpec.eo_mod_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_39
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2emod_5ftotal.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_39 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 39 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_39_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_39_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_39 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_39_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_mod_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mod_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_39
  · simp only [ite_true]
    exact case_39_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_40_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_40_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_40 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_40 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_40_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_40
  store_step with CtorSpec.eo__40int_5fdiv_5fby_5fzero.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_40
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v4 dropping hinv2 s2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eNumeral.construct s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v4 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ediv.construct s4 e_v7 (by rw [he_v7]; rfl) h_v4 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v4 h_v6 he_v7 hinv4 e_v7 s4 v4 v6
  case_done hinv5 hG with h_v7 in EoCases.__eo_to_smt.case_40 using hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 40 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_40_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_40_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_40 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_40 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_40_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40int_5fdiv_5fby_5fzero as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_int_div_by_zero) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_40
  · simp only [ite_true]
    exact case_40_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_41_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_41_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_41 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_41 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_41_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_41
  store_step with CtorSpec.eo__40mod_5fby_5fzero.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_41
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v4 dropping hinv2 s2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eNumeral.construct s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v4 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2emod.construct s4 e_v7 (by rw [he_v7]; rfl) h_v4 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v4 h_v6 he_v7 hinv4 e_v7 s4 v4 v6
  case_done hinv5 hG with h_v7 in EoCases.__eo_to_smt.case_41 using hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 41 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_41_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_41_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_41 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_41 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_41_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40mod_5fby_5fzero as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_mod_by_zero) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_41
  · simp only [ite_true]
    exact case_41_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_42_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_42_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_42 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_42 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_42_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_42
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_42
  store_step with CtorSpec.eo_select.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_42
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eselect.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_42 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 42 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_42_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_42_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_42 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_42 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_42_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_select as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.select) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_42
  · simp only [ite_true]
    exact case_42_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_43_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_43_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_43 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_43 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_43_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_43
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_43
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_43
  store_step with CtorSpec.eo_store.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_43
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estore.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_43 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 43 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_43_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_43_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_43 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_43 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_43_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_store as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.store) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_43
  · simp only [ite_true]
    exact case_43_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_44_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_44_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_44 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_44 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_44_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_44
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_44
  store_step with CtorSpec.eo__40array_5fdeq_5fdiff.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_44
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24smtx_5ftypeof s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24eo_5fto_5fsmt s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v7 h_v9 dropping hinv4 s4
  store_step with ih.eo__24eo_5fto_5fsmt s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v7 h_v9 h_v10 dropping h_v2 hinv5 s5 v2
  store_step with ih.eo__24smtx_5ftypeof s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v7 h_v9 h_v10 dropping h_v11 hinv6 s6 v11
  store_step with ih.eo__24eo_5fto_5fsmt_5farray_5fdeq_5fdiff s7 v7 v9 v10 v12 _ _ _ _ hinv7 h64 (hG.rem hrem) h_v7 h_v9 h_v10 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v10 h_v12 h_v7 h_v9 hinv7 s7 v10 v12 v7 v9
  case_done hinv8 hG with h_v13 in EoCases.__eo_to_smt.case_44 using hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 44 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_44_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_44_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_44 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_44 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_44_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40array_5fdeq_5fdiff as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_array_deq_diff) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_44
  · simp only [ite_true]
    exact case_44_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_45_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_45_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_45 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_45 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_45_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_45
  store_step with CtorSpec.eo__40bvsize.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_45
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with ih.eo__24smtx_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5fto_5fsmt_5fbv_5fsize s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 dropping h_v6 hinv4 s4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.native_spec_zleq s5 e_v8 (by rw [he_v8]; rfl) h_v4 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v4 h_v7 he_v8 hinv5 e_v8 s5 v4 v7
  rw [← Bridge.native_zleq] at h_v8
  have h_ite_v15 := (show if_4_eo__24eo_5fto_5fsmt s6 v8 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24eo_5fto_5fsmt
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_native h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with ih.eo__24eo_5fto_5fsmt s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v2 h_v8 v2 v8
      store_step with ih.eo__24smtx_5ftypeof s7 v9 _ hinv7 h64 (hG.rem hrem) h_v9 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v9 v9
      store_step with ih.eo__24eo_5fto_5fsmt_5fbv_5fsize s8 v10 _ hinv8 h64 (hG.rem hrem) h_v10 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 hinv8 s8 v10
      step as ⟨e_v12, he_v12⟩
      store_step with CtorSpec.eo__24emb_5fsm_2eNumeral.construct s9 e_v12 (by rw [he_v12]; rfl) h_v11 hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying dropping h_v11 he_v12 hinv9 e_v12 s9 v11
      step as ⟨e_v13, he_v13⟩
      store_step with CtorSpec.eo__24emb_5fsm_2e_40purify.construct s10 e_v13 (by rw [he_v13]; rfl) h_v12 hinv10 h64 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying dropping h_v12 he_v13 hinv10 e_v13 s10 v12
      ite_done hinv11 hG with (native_ite_true_rep _ hx_9 h_v13)
    · ite_branch hbv_9
      store_step with CtorSpec.eo__24emb_5fsm_2eNone.constant s6 hinv6 h64 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying dropping h_v2 h_v8 hinv6 s6 v2 v8
      ite_done hinv7 hG with (native_ite_false_rep _ hx_9 h_v14))
  store_step with h_ite_v15 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 h_v8 hinv6 s6 v2 v8
  case_done hinv7 hG with h_v15 in EoCases.__eo_to_smt.case_45 using hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 45 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_45_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_45_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_45 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_45 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_45_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40bvsize as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_bvsize) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_45
  · simp only [ite_true]
    exact case_45_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_46_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_46_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_46 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_46 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_46_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_46
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_46
  store_step with CtorSpec.eo_concat.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_46
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2econcat.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_46 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 46 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_46_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_46_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_46 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_46 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_46_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_concat as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_46
  · simp only [ite_true]
    exact case_46_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_47_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_47_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_47 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_47_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_47
  pat_destruct CtorSpec.eo_extract.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__eo_to_smt.case_47
  obtain ⟨hn_v4, hn_v5⟩ := CtorSpec.eo_extract.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v6 dropping h_v5 hinv1 s1 v5
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v6 h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eextract.construct s3 e_v9 (by rw [he_v9]; rfl) h_v6 h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v6 h_v7 h_v8 he_v9 hinv3 e_v9 s3 v6 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_47 using hn_v1 hn_v2 hn_v4 hn_v5

theorem case_48_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_48_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_48 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_48 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_48_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_48
  pat_destruct CtorSpec.eo_repeat.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_48
  obtain hn_v4 := CtorSpec.eo_repeat.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2erepeat.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_to_smt.case_48 using hn_v1 hn_v2 hn_v4

theorem case_49_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_49_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_49 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_49 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_49_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_49
  store_step with CtorSpec.eo_bvnot.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_49
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnot.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_49 using hn_v1 hn_v2

/-- Case 49 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_49_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_49_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_49 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_49 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_49_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvnot as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvnot) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_49
  · simp only [ite_true]
    exact case_49_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_50_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_50_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_50 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_50 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_50_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_50
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_50
  store_step with CtorSpec.eo_bvand.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_50
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvand.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_50 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 50 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_50_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_50_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_50 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_50 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_50_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvand as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvand) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_50
  · simp only [ite_true]
    exact case_50_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_51_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_51_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_51 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_51 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_51_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_51
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_51
  store_step with CtorSpec.eo_bvor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_51
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_51 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 51 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_51_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_51_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_51 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_51 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_51_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_51
  · simp only [ite_true]
    exact case_51_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_52_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_52_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_52 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_52 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_52_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_52
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_52
  store_step with CtorSpec.eo_bvnand.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_52
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnand.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_52 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 52 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_52_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_52_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_52 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_52 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_52_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvnand as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvnand) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_52
  · simp only [ite_true]
    exact case_52_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_53_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_53_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_53 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_53 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_53_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_53
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_53
  store_step with CtorSpec.eo_bvnor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_53
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_53 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 53 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_53_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_53_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_53 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_53 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_53_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvnor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvnor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_53
  · simp only [ite_true]
    exact case_53_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_54_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_54_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_54 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_54 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_54_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_54
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_54
  store_step with CtorSpec.eo_bvxor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_54
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvxor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_54 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 54 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_54_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_54_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_54 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_54 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_54_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvxor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvxor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_54
  · simp only [ite_true]
    exact case_54_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_55_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_55_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_55 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_55_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_55
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_55
  store_step with CtorSpec.eo_bvxnor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_55
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvxnor.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_55 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 55 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_55_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_55_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_55 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_55_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvxnor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvxnor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_55
  · simp only [ite_true]
    exact case_55_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_56_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_56_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_56 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_56 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_56_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_56
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_56
  store_step with CtorSpec.eo_bvcomp.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_56
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvcomp.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_56 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 56 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_56_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_56_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_56 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_56 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_56_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvcomp as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvcomp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_56
  · simp only [ite_true]
    exact case_56_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_57_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_57_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_57 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_57 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_57_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_57
  store_step with CtorSpec.eo_bvneg.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_57
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvneg.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_57 using hn_v1 hn_v2

/-- Case 57 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_57_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_57_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_57 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_57 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_57_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvneg as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvneg) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_57
  · simp only [ite_true]
    exact case_57_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_58_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_58_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_58 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_58 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_58_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_58
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_58
  store_step with CtorSpec.eo_bvadd.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_58
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvadd.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_58 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 58 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_58_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_58_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_58 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_58 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_58_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvadd as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvadd) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_58
  · simp only [ite_true]
    exact case_58_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_59_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_59_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_59 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_59 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_59_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_59
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_59
  store_step with CtorSpec.eo_bvmul.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_59
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvmul.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_59 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 59 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_59_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_59_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_59 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_59 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_59_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvmul as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvmul) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_59
  · simp only [ite_true]
    exact case_59_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_60_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_60_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_60 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_60 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_60_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_60
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_60
  store_step with CtorSpec.eo_bvudiv.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_60
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvudiv.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_60 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 60 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_60_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_60_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_60 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_60 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_60_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvudiv as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvudiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_60
  · simp only [ite_true]
    exact case_60_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_61_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_61_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_61 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_61 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_61_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_61
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_61
  store_step with CtorSpec.eo_bvurem.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_61
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvurem.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_61 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 61 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_61_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_61_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_61 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_61 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_61_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvurem as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvurem) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_61
  · simp only [ite_true]
    exact case_61_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_62_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_62_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_62 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_62 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_62_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_62
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_62
  store_step with CtorSpec.eo_bvsub.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_62
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsub.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_62 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 62 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_62_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_62_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_62 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_62 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_62_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsub as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsub) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_62
  · simp only [ite_true]
    exact case_62_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_63_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_63_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_63 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_63_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_63
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_63
  store_step with CtorSpec.eo_bvsdiv.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_63
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsdiv.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_63 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 63 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_63_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_63_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_63 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_63_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsdiv as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsdiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_63
  · simp only [ite_true]
    exact case_63_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_64_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_64_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_64 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_64 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_64_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_64
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_64
  store_step with CtorSpec.eo_bvsrem.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_64
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsrem.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_64 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 64 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_64_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_64_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_64 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_64 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_64_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsrem as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsrem) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_64
  · simp only [ite_true]
    exact case_64_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_65_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_65_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_65 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_65 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_65_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_65
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_65
  store_step with CtorSpec.eo_bvsmod.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_65
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsmod.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_65 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 65 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_65_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_65_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_65 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_65 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_65_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsmod as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsmod) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_65
  · simp only [ite_true]
    exact case_65_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_66_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_66_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_66 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_66 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_66_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_66
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_66
  store_step with CtorSpec.eo_bvult.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_66
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvult.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_66 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 66 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_66_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_66_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_66 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_66 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_66_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvult) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_66
  · simp only [ite_true]
    exact case_66_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_67_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_67_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_67 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_67 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_67_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_67
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_67
  store_step with CtorSpec.eo_bvule.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_67
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvule.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_67 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 67 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_67_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_67_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_67 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_67 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_67_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvule as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvule) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_67
  · simp only [ite_true]
    exact case_67_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_68_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_68_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_68 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_68 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_68_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_68
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_68
  store_step with CtorSpec.eo_bvugt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_68
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvugt.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_68 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 68 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_68_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_68_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_68 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_68 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_68_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvugt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvugt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_68
  · simp only [ite_true]
    exact case_68_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_69_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_69_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_69 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_69 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_69_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_69
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_69
  store_step with CtorSpec.eo_bvuge.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_69
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvuge.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_69 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 69 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_69_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_69_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_69 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_69 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_69_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvuge as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvuge) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_69
  · simp only [ite_true]
    exact case_69_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_70_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_70_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_70 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_70 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_70_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_70
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_70
  store_step with CtorSpec.eo_bvslt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_70
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvslt.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_70 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 70 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_70_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_70_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_70 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_70 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_70_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvslt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvslt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_70
  · simp only [ite_true]
    exact case_70_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_71_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_71_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_71 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_71_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_71
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_71
  store_step with CtorSpec.eo_bvsle.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_71
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsle.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_71 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 71 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_71_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_71_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_71 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_71_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsle as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsle) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_71
  · simp only [ite_true]
    exact case_71_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_72_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_72_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_72 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_72 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_72_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_72
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_72
  store_step with CtorSpec.eo_bvsgt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_72
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsgt.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_72 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 72 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_72_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_72_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_72 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_72 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_72_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsgt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsgt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_72
  · simp only [ite_true]
    exact case_72_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_73_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_73_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_73 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_73 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_73_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_73
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_73
  store_step with CtorSpec.eo_bvsge.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_73
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsge.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_73 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 73 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_73_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_73_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_73 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_73 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_73_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsge as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsge) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_73
  · simp only [ite_true]
    exact case_73_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_74_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_74_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_74 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_74 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_74_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_74
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_74
  store_step with CtorSpec.eo_bvshl.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_74
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvshl.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_74 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 74 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_74_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_74_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_74 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_74 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_74_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvshl as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvshl) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_74
  · simp only [ite_true]
    exact case_74_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_75_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_75_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_75 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_75 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_75_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_75
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_75
  store_step with CtorSpec.eo_bvlshr.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_75
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvlshr.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_75 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 75 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_75_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_75_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_75 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_75 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_75_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvlshr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvlshr) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_75
  · simp only [ite_true]
    exact case_75_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_76_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_76_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_76 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_76 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_76_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_76
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_76
  store_step with CtorSpec.eo_bvashr.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_76
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvashr.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_76 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 76 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_76_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_76_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_76 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_76 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_76_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvashr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvashr) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_76
  · simp only [ite_true]
    exact case_76_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_77_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_77_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_77 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_77 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_77_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_77
  pat_destruct CtorSpec.eo_zero_5fextend.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_77
  obtain hn_v4 := CtorSpec.eo_zero_5fextend.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ezero_5fextend.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_to_smt.case_77 using hn_v1 hn_v2 hn_v4

theorem case_78_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_78_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_78 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_78 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_78_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_78
  pat_destruct CtorSpec.eo_sign_5fextend.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_78
  obtain hn_v4 := CtorSpec.eo_sign_5fextend.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2esign_5fextend.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_to_smt.case_78 using hn_v1 hn_v2 hn_v4

theorem case_79_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_79_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_79 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_79 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_79_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_79
  pat_destruct CtorSpec.eo_rotate_5fleft.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_79
  obtain hn_v4 := CtorSpec.eo_rotate_5fleft.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2erotate_5fleft.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_to_smt.case_79 using hn_v1 hn_v2 hn_v4

theorem case_80_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_80_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_80 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_80 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_80_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_80
  pat_destruct CtorSpec.eo_rotate_5fright.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_80
  obtain hn_v4 := CtorSpec.eo_rotate_5fright.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fsm_2erotate_5fright.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_to_smt.case_80 using hn_v1 hn_v2 hn_v4

theorem case_81_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_81_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_81 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_81 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_81_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_81
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_81
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_81
  store_step with CtorSpec.eo_bvite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_81
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v10 dropping hinv2 s2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v10 h_v11 dropping hinv3 s3
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s4 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v10 dropping h_v11 h_v12 he_v13 hinv4 e_v13 s4 v11 v12
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3d.construct s5 e_v14 (by rw [he_v14]; rfl) h_v10 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v13 he_v14 hinv5 e_v14 s5 v10 v13
  store_step with ih.eo__24eo_5fto_5fsmt s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v14 dropping h_v5 hinv6 s6 v5
  store_step with ih.eo__24eo_5fto_5fsmt s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v14 h_v15 dropping h_v2 hinv7 s7 v2
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eite.construct s8 e_v17 (by rw [he_v17]; rfl) h_v14 h_v15 h_v16 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying dropping h_v14 h_v15 h_v16 he_v17 hinv8 e_v17 s8 v14 v15 v16
  case_done hinv9 hG with h_v17 in EoCases.__eo_to_smt.case_81 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 81 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_81_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_81_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_81 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_81 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_81_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_bvite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_81
  · simp only [ite_true]
    exact case_81_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_82_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_82_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_82 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_82 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_82_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_82
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_82
  store_step with CtorSpec.eo_bvuaddo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_82
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvuaddo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_82 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 82 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_82_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_82_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_82 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_82 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_82_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvuaddo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvuaddo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_82
  · simp only [ite_true]
    exact case_82_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_83_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_83_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_83 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_83 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_83_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_83
  store_step with CtorSpec.eo_bvnego.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_83
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnego.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_83 using hn_v1 hn_v2

/-- Case 83 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_83_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_83_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_83 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_83 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_83_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvnego as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvnego) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_83
  · simp only [ite_true]
    exact case_83_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_84_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_84_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_84 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_84 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_84_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_84
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_84
  store_step with CtorSpec.eo_bvsaddo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_84
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsaddo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_84 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 84 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_84_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_84_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_84 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_84 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_84_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsaddo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsaddo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_84
  · simp only [ite_true]
    exact case_84_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_85_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_85_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_85 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_85 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_85_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_85
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_85
  store_step with CtorSpec.eo_bvumulo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_85
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvumulo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_85 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 85 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_85_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_85_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_85 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_85 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_85_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvumulo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvumulo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_85
  · simp only [ite_true]
    exact case_85_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_86_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_86_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_86 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_86 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_86_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_86
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_86
  store_step with CtorSpec.eo_bvsmulo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_86
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsmulo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_86 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 86 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_86_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_86_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_86 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_86 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_86_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsmulo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsmulo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_86
  · simp only [ite_true]
    exact case_86_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_87_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_87_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_87 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_87 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_87_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_87
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_87
  store_step with CtorSpec.eo_bvusubo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_87
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvusubo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_87 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 87 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_87_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_87_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_87 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_87 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_87_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvusubo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvusubo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_87
  · simp only [ite_true]
    exact case_87_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_88_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_88_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_88 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_88 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_88_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_88
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_88
  store_step with CtorSpec.eo_bvssubo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_88
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvssubo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_88 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 88 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_88_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_88_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_88 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_88 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_88_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvssubo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvssubo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_88
  · simp only [ite_true]
    exact case_88_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_89_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_89_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_89 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_89 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_89_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_89
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_89
  store_step with CtorSpec.eo_bvsdivo.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_89
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvsdivo.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_89 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 89 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_89_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_89_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_89 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_89 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_89_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsdivo as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsdivo) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_89
  · simp only [ite_true]
    exact case_89_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_90_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_90_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_90 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_90 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_90_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_90
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_90
  store_step with CtorSpec.eo_bvultbv.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_90
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvult.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping hinv4 s4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v9 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s7 1#u32 (1) (by rfl) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 h_v12 dropping hinv7 s7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v9 h_v12 h_v13 dropping hinv8 s8
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s9 e_v15 (by rw [he_v15]; rfl) h_v13 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v9 h_v12 dropping h_v13 h_v14 he_v15 hinv9 e_v15 s9 v13 v14
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eite.construct s10 e_v16 (by rw [he_v16]; rfl) h_v9 h_v12 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v12 h_v15 h_v9 he_v16 hinv10 e_v16 s10 v12 v15 v9
  case_done hinv11 hG with h_v16 in EoCases.__eo_to_smt.case_90 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 90 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_90_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_90_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_90 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_90 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_90_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvultbv as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvultbv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_90
  · simp only [ite_true]
    exact case_90_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_91_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_91_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_91 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_91 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_91_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_91
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_91
  store_step with CtorSpec.eo_bvsltbv.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_91
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvslt.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping hinv4 s4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v9 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s7 1#u32 (1) (by rfl) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 h_v12 dropping hinv7 s7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v9 h_v12 h_v13 dropping hinv8 s8
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s9 e_v15 (by rw [he_v15]; rfl) h_v13 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v9 h_v12 dropping h_v13 h_v14 he_v15 hinv9 e_v15 s9 v13 v14
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eite.construct s10 e_v16 (by rw [he_v16]; rfl) h_v9 h_v12 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v12 h_v15 h_v9 he_v16 hinv10 e_v16 s10 v12 v15 v9
  case_done hinv11 hG with h_v16 in EoCases.__eo_to_smt.case_91 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 91 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_91_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_91_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_91 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_91 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_91_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsltbv as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsltbv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_91
  · simp only [ite_true]
    exact case_91_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_92_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_92_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_92 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_92 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_92_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_92
  store_step with CtorSpec.eo_bvredand.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_92
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v4 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24smtx_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v4 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5fto_5fsmt_5fbv_5fsize s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v4 dropping h_v6 hinv4 s4 v6
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v4 h_v7 dropping hinv5 s5
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s6 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v4 dropping h_v7 h_v8 he_v9 hinv6 e_v9 s6 v7 v8
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnot.construct s7 e_v10 (by rw [he_v10]; rfl) h_v9 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v4 dropping h_v9 he_v10 hinv7 e_v10 s7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvcomp.construct s8 e_v11 (by rw [he_v11]; rfl) h_v4 h_v10 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 h_v4 he_v11 hinv8 e_v11 s8 v10 v4
  case_done hinv9 hG with h_v11 in EoCases.__eo_to_smt.case_92 using hn_v1 hn_v2

/-- Case 92 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_92_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_92_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_92 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_92 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_92_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvredand as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvredand) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_92
  · simp only [ite_true]
    exact case_92_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_93_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_93_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_93 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_93 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_93_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_93
  store_step with CtorSpec.eo_bvredor.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_93
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v4 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24smtx_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v4 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5fto_5fsmt_5fbv_5fsize s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v4 dropping h_v6 hinv4 s4 v6
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v4 h_v7 dropping hinv5 s5
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s6 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v4 dropping h_v7 h_v8 he_v9 hinv6 e_v9 s6 v7 v8
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvcomp.construct s7 e_v10 (by rw [he_v10]; rfl) h_v4 h_v9 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v4 h_v9 he_v10 hinv7 e_v10 s7 v4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fsm_2ebvnot.construct s8 e_v11 (by rw [he_v11]; rfl) h_v10 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 he_v11 hinv8 e_v11 s8 v10
  case_done hinv9 hG with h_v11 in EoCases.__eo_to_smt.case_93 using hn_v1 hn_v2

/-- Case 93 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_93_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_93_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_93 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_93 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_93_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvredor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvredor) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_93
  · simp only [ite_true]
    exact case_93_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_94_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_94_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_94 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_94 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_94_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_94
  pat_destruct CtorSpec.eo__40bit.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_to_smt.case_94
  obtain hn_v4 := CtorSpec.eo__40bit.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5fto_5fsmt s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5fto_5fsmt s1 v4 _ hinv1 h64 (hG.rem hrem) h_v4 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v2 h_v5 dropping h_v4 hinv1 s1 v4
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying h_v5 h_v6 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eextract.construct s3 e_v8 (by rw [he_v8]; rfl) h_v5 h_v6 h_v7 hinv3 h64 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_v5 h_v6 h_v7 he_v8 hinv3 e_v8 s3 v5 v6 v7
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying h_v8 dropping hinv4 s4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying h_v8 h_v9 dropping hinv5 s5
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s6 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv6 h64 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying h_v8 dropping h_v10 h_v9 he_v11 hinv6 e_v11 s6 v10 v9
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo__24emb_5fsm_2e_3d.construct s7 e_v12 (by rw [he_v12]; rfl) h_v8 h_v11 hinv7 h64 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying dropping h_v11 h_v8 he_v12 hinv7 e_v12 s7 v11 v8
  case_done hinv8 hG with h_v12 in EoCases.__eo_to_smt.case_94 using hn_v1 hn_v2 hn_v4

theorem case_95_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_95_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_95 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_95 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_95_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_95
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_95
  store_step with CtorSpec.eo__40from_5fbools.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_95
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v5 hinv2 s2 v5
  simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping hinv3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v7 h_v8 h_v9 dropping hinv4 s4
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s5 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v7 h_v8 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v7 h_v8 h_v11 dropping hinv6 s6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.raw_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v7 h_v8 h_v11 h_v12 dropping hinv7 s7
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eBinary.construct s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v7 h_v8 h_v11 dropping h_v12 h_v13 he_v14 hinv8 e_v14 s8 v12 v13
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__24emb_5fsm_2eite.construct s9 e_v15 (by rw [he_v15]; rfl) h_v8 h_v11 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v7 dropping h_v11 h_v14 h_v8 he_v15 hinv9 e_v15 s9 v11 v14 v8
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fsm_2econcat.construct s10 e_v16 (by rw [he_v16]; rfl) h_v7 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v15 h_v7 he_v16 hinv10 e_v16 s10 v15 v7
  case_done hinv11 hG with h_v16 in EoCases.__eo_to_smt.case_95 using hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 95 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_95_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_95_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_95 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_95 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_95_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40from_5fbools as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_from_bools) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_95
  · simp only [ite_true]
    exact case_95_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_96_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_96_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_96 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_96 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_96_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_to_smt.case_96
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5fto_5fsmt_5ftype s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5fto_5fsmt_5fseq_2eempty s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_v2 hinv1 s1 v2
  case_done hinv2 hG with h_v3 in EoCases.__eo_to_smt.case_96 using hn_v1

/-- Case 96 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_96_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_96_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_96 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_96 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_96_eo__24eo_5fto_5fsmt s a0 = case_96_eo__24eo_5fto_5fsmt s a0 from by
    unfold try_96_eo__24eo_5fto_5fsmt case_96_eo__24eo_5fto_5fsmt
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_96_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_97_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_97_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_97 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_97 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_97_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_97
  store_step with CtorSpec.eo_str_2elen.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_97
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2elen.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_97 using hn_v1 hn_v2

/-- Case 97 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_97_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_97_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_97 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_97 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_97_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2elen as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_97
  · simp only [ite_true]
    exact case_97_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_98_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_98_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_98 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_98 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_98_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_98
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_98
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_98
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2e_2b_2b.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_98 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 98 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_98_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_98_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_98 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_98 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_98_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_98
  · simp only [ite_true]
    exact case_98_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_99_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_99_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_99 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_99 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_99_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_99
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_99
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_99
  store_step with CtorSpec.eo_str_2esubstr.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_99
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2esubstr.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_99 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 99 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_99_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_99_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_99 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_99 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_99_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2esubstr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_99
  · simp only [ite_true]
    exact case_99_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_100_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_100_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_100 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_100 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_100_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_100
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_100
  store_step with CtorSpec.eo_str_2econtains.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_100
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2econtains.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_100 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 100 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_100_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_100_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_100 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_100 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_100_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2econtains as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_contains) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_100
  · simp only [ite_true]
    exact case_100_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_101_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_101_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_101 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_101 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_101_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_101
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_101
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_101
  store_step with CtorSpec.eo_str_2ereplace.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_101
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2ereplace.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_101 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 101 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_101_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_101_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_101 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_101 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_101_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_101
  · simp only [ite_true]
    exact case_101_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_102_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_102_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_102 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_102 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_102_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_102
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_102
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_102
  store_step with CtorSpec.eo_str_2eindexof.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_102
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eindexof.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_102 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 102 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_102_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_102_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_102 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_102 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_102_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eindexof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_102
  · simp only [ite_true]
    exact case_102_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_103_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_103_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_103 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_103 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_103_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_103
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_103
  store_step with CtorSpec.eo_str_2eat.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_103
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eat.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_103 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 103 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_103_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_103_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_103 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_103 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_103_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2eat as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_at) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_103
  · simp only [ite_true]
    exact case_103_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_104_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_104_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_104 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_104 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_104_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_104
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_104
  store_step with CtorSpec.eo_str_2eprefixof.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_104
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eprefixof.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_104 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 104 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_104_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_104_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_104 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_104 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_104_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2eprefixof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_prefixof) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_104
  · simp only [ite_true]
    exact case_104_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_105_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_105_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_105 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_105 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_105_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_105
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_105
  store_step with CtorSpec.eo_str_2esuffixof.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_105
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2esuffixof.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_105 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 105 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_105_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_105_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_105 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_105 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_105_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2esuffixof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_suffixof) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_105
  · simp only [ite_true]
    exact case_105_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_106_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_106_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_106 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_106 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_106_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_106
  store_step with CtorSpec.eo_str_2erev.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_106
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2erev.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_106 using hn_v1 hn_v2

/-- Case 106 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_106_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_106_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_106 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_106 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_106_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2erev as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_rev) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_106
  · simp only [ite_true]
    exact case_106_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_107_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_107_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_107 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_107 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_107_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_107
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_107
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_107
  store_step with CtorSpec.eo_str_2eupdate.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_107
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eupdate.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_107 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 107 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_107_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_107_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_107 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_107 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_107_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eupdate as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_update) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_107
  · simp only [ite_true]
    exact case_107_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_108_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_108_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_108 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_108 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_108_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_108
  store_step with CtorSpec.eo_str_2eto_5flower.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_108
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eto_5flower.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_108 using hn_v1 hn_v2

/-- Case 108 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_108_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_108_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_108 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_108 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_108_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5flower as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_lower) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_108
  · simp only [ite_true]
    exact case_108_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_109_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_109_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_109 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_109 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_109_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_109
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_109
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eto_5fupper.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_109 using hn_v1 hn_v2

/-- Case 109 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_109_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_109_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_109 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_109 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_109_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fupper as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_upper) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_109
  · simp only [ite_true]
    exact case_109_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_110_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_110_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_110 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_110 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_110_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_110
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_110
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eto_5fcode.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_110 using hn_v1 hn_v2

/-- Case 110 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_110_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_110_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_110 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_110 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_110_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_110
  · simp only [ite_true]
    exact case_110_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_111_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_111_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_111 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_111_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_111
  store_step with CtorSpec.eo_str_2efrom_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_111
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fcode.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_111 using hn_v1 hn_v2

/-- Case 111 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_111_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_111_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_111 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_111_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_111
  · simp only [ite_true]
    exact case_111_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_112_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_112_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_112 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_112 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_112_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_112
  store_step with CtorSpec.eo_str_2eis_5fdigit.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_112
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eis_5fdigit.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_112 using hn_v1 hn_v2

/-- Case 112 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_112_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_112_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_112 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_112 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_112_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eis_5fdigit as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_is_digit) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_112
  · simp only [ite_true]
    exact case_112_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_113_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_113_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_113 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_113 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_113_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_113
  store_step with CtorSpec.eo_str_2eto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_113
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2eto_5fint.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_113 using hn_v1 hn_v2

/-- Case 113 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_113_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_113_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_113 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_113 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_113_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_113
  · simp only [ite_true]
    exact case_113_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_114_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_114_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_114 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_114 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_114_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_114
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_114
  store_step with ih.eo__24eo_5fto_5fsmt s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2efrom_5fint.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_to_smt.case_114 using hn_v1 hn_v2

/-- Case 114 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_114_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_114_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_114 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_114 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_114_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_114
  · simp only [ite_true]
    exact case_114_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_115_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_115_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_115 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_115 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_115_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_115
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_115
  store_step with CtorSpec.eo_str_2e_3c.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_115
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2e_3c.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_115 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 115 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_115_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_115_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_115 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_115 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_115_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_lt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_115
  · simp only [ite_true]
    exact case_115_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_116_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_116_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_116 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_116 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_116_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_116
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_116
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_116
  store_step with ih.eo__24eo_5fto_5fsmt s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5fto_5fsmt s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2e_3c_3d.construct s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_to_smt.case_116 using hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 116 of `$eo_to_smt`, called behind the test of its first pattern. -/
theorem try_116_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_116_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_116 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_116 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_116_eo__24eo_5fto_5fsmt
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_to_smt.case_116
  · simp only [ite_true]
    exact case_116_eo__24eo_5fto_5fsmt_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_117_eo__24eo_5fto_5fsmt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_117_eo__24eo_5fto_5fsmt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_to_smt.case_117 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_to_smt.case_117 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_117_eo__24eo_5fto_5fsmt
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_117
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_117
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_to_smt.case_117
  store_step with CtorSpec.eo_str_2ereplace_5fall.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_to_smt.case_117
  store_step with ih.eo__24eo_5fto_5fsmt s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5fto_5fsmt s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5fto_5fsmt s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fsm_2estr_2ereplace_5fall.construct s4 e_v13 (by rw [he_v13]; rfl) h_v10 h_v11 h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 he_v13 hinv4 e_v13 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_to_smt.case_117 using hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

end pathos_compiled_checker
