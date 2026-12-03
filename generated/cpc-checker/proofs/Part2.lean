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

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_0
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_bvnot.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_not.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  store_step with ih.eo__24bv_5fbitblast_5fapply_5funary s2 v4 v2 _ _ hinv2 h64 (hG.rem hrem) h_v4 h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__bv_mk_bitblast_step.case_0 using hn_a0 hn_v1 hn_v2

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__3d.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_1
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_and.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s2 v5 v2 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 h_v5 hinv2 s2 v2 v5
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__bv_mk_bitblast_step.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvult.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_2
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitblast_5fult s2 v5 v2 v7 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v2 h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__bv_mk_bitblast_step.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_3_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_3
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvule.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_3
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitblast_5fult s2 v5 v2 v7 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v2 h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__bv_mk_bitblast_step.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_4_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvslt.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_4
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v8 hinv2 e_v8 s2 v5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s3 e_v9 (by rw [he_v9]; exact empty_args) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v8 dropping he_v9 hinv3 e_v9 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_v2 hinv4 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v2 h_v9 he_v10 hinv4 e_v10 s4 v2 v9
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v8 h_v10 dropping hinv5 s5
  store_step with ih.eo__24bv_5fbitblast_5fslt_5fimpl s6 v8 v10 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v8 h_v10 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v10 h_v11 h_v8 hinv6 s6 v10 v11 v8
  case_done hinv7 hG with h_v12 in EoCases.__bv_mk_bitblast_step.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_5_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_5
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvsle.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_5
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v8 hinv2 e_v8 s2 v5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s3 e_v9 (by rw [he_v9]; exact empty_args) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v8 dropping he_v9 hinv3 e_v9 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_v2 hinv4 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v2 h_v9 he_v10 hinv4 e_v10 s4 v2 v9
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v8 h_v10 dropping hinv5 s5
  store_step with ih.eo__24bv_5fbitblast_5fslt_5fimpl s6 v8 v10 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v8 h_v10 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v10 h_v11 h_v8 hinv6 s6 v10 v11 v8
  case_done hinv7 hG with h_v12 in EoCases.__bv_mk_bitblast_step.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_6_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_6
  pat_destruct CtorSpec.eo_extract.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__bv_mk_bitblast_step.case_6
  obtain ⟨hn_v4, hn_v5⟩ := CtorSpec.eo_extract.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24bv_5fbitblast_5fsubsequence s v5 v4 v2 _ _ _ hinv h64 hrem h_v5 h_v4 h_v2 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying dropping h_a0 h_v1 h_v2 h_v4 h_v5 v1 v2 v4 v5
  case_done hinv1 hG with h_v6 in EoCases.__bv_mk_bitblast_step.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_7_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_7
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_concat.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_7
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_concat.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__bv_mk_bitblast_step.case_7 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_8_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_8_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_8
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvor.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_8
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_bvor.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_or.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s3 v7 v8 v2 v5 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__bv_mk_bitblast_step.case_8 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_9_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_9_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_9
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvand.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_9
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_bvand.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_and.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s3 v7 v8 v2 v5 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__bv_mk_bitblast_step.case_9 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_10_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_10_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_10
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_10
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvxor.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_10
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_bvxor.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_xor.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s3 v7 v8 v2 v5 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__bv_mk_bitblast_step.case_10 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_11_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_11_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_11
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_11
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvxnor.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_11
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__3d.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fbinary s2 v7 v5 v2 _ _ _ hinv2 h64 (hG.rem hrem) h_v7 h_v5 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__bv_mk_bitblast_step.case_11 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_12_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_12_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_12
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_12
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvadd.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_12
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fadd s1 v2 v5 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v2 h_v4 h_v5 h_v6 hinv1 s1 v2 v4 v5 v6
  case_done hinv2 hG with h_v7 in EoCases.__bv_mk_bitblast_step.case_12 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_13_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_13_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_13
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_13
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvmul.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_13
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fmul s1 v2 v5 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v2 h_v4 h_v5 h_v6 hinv1 s1 v2 v4 v5 v6
  case_done hinv2 hG with h_v7 in EoCases.__bv_mk_bitblast_step.case_13 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_14_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_14_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_14
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_14
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvudiv.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_14
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_and.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 h_v9 dropping hinv4 s4
  store_step with ih.eo__24bv_5fbitwidth s5 v10 _ hinv5 h64 (hG.rem hrem) h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 h_v9 dropping h_v10 hinv5 s5 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v12 (by rw [he_v12]; rfl) h_v8 h_v9 h_v11 hinv6 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 h_v9 he_v12 hinv6 e_v12 s6 v11 v8 v9
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s7 v2 v12 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v12 hinv7 s7 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v7 h_v13 hinv8 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v13 h_v7 he_v14 hinv8 e_v14 s8 v13 v7
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s9 e_v15 (by rw [he_v15]; exact empty_args) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v14 dropping he_v15 hinv9 e_v15 s9
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 dropping hinv10 s10
  store_step with ih.eo__24eo_5ftypeof s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 h_v16 dropping hinv11 s11
  store_step with ih.eo__24bv_5fbitwidth s12 v17 _ hinv12 h64 (hG.rem hrem) h_v17 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 h_v16 dropping h_v17 hinv12 s12 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v19 (by rw [he_v19]; rfl) h_v15 h_v16 h_v18 hinv13 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v14 dropping h_v15 h_v16 h_v18 he_v19 hinv13 e_v19 s13 v15 v16 v18
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s14 e_v20 (by rw [he_v20]; exact empty_args) hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping he_v20 hinv14 e_v20 s14
  store_step with Store.literal_boolean_spec s15 false hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v20 dropping hinv15 s15
  store_step with ih.eo__24eo_5ftypeof s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v20 h_v21 dropping hinv16 s16
  store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v20 h_v21 dropping h_v22 hinv17 s17 v22
  step as ⟨e_v24, he_v24⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s18 e_v24 (by rw [he_v24]; rfl) h_v20 h_v21 h_v23 hinv18 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v20 h_v21 h_v23 he_v24 hinv18 e_v24 s18 v20 v21 v23
  store_step with ih.eo__24eo_5ftypeof s19 v5 _ hinv19 h64 (hG.rem hrem) h_v5 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping hinv19 s19
  store_step with ih.eo__24bv_5fbitwidth s20 v25 _ hinv20 h64 (hG.rem hrem) h_v25 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_v25 hinv20 s20 v25
  step as ⟨e_v27, he_v27⟩
  store_step with Store.builtin_spec_is_neg s21 e_v27 (by rw [he_v27]; rfl) h_v26 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_v26 he_v27 hinv21 e_v27 s21 v26
  store_step with Store.literal_boolean_spec s22 false hinv22 h64 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v27 dropping hinv22 s22
  have h_req_v36 := (show requires_0_eo__24bv_5fmk_5fbitblast_5fstep s23 v27 v28 v5 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s23
    req_same v27 v28 with h_v27 h_v28 using hinv23 hG
    req_stuck h_v27 as hq_v27 using hinv23 hG
    step as ⟨e_v29, he_v29⟩
    store_step with CtorSpec.eo__40_40TypedList_2econs.construct s23 e_v29 (by rw [he_v29]; exact empty_args) hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_v27 h_v28 he_v29 hinv23 e_v29 s23 v27 v28
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v29 dropping hinv24 s24
    store_step with ih.eo__24eo_5ftypeof s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v29 h_v30 dropping hinv25 s25
    store_step with ih.eo__24bv_5fbitwidth s26 v31 _ hinv26 h64 (hG.rem hrem) h_v31 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v29 h_v30 dropping h_v31 hinv26 s26 v31
    step as ⟨e_v33, he_v33⟩
    store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v33 (by rw [he_v33]; rfl) h_v29 h_v30 h_v32 hinv27 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_v29 h_v30 h_v32 he_v33 hinv27 e_v33 s27 v29 v30 v32
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s28 0#u32 (0) (by scalar_tac) hinv28 h64 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v33 dropping hinv28 s28
    store_step with ih.eo__24iota_5frec s29 v33 v34 _ _ hinv29 h64 (hG.rem hrem) h_v33 h_v34 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_v33 h_v34 hinv29 s29 v33 v34
    req_done hinv30 hG with h_v35 using hq_v27)
  store_step with h_req_v36 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping h_req_v36 h_v27 h_v28 hinv23 s23 v27 v28
  store_step with ih.eo__24bv_5fdiv_5fmod_5fimpl s31 v5 v2 v24 v36 _ _ _ _ hinv31 h64 (hG.rem hrem) h_v5 h_v2 h_v24 h_v36 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v14 h_v19 dropping h_v2 h_v24 h_v36 h_v5 hinv31 s31 v2 v24 v36 v5
  store_step with ih.eo__24pair_5ffirst s32 v37 _ hinv32 h64 (hG.rem hrem) h_v37 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v14 h_v19 dropping h_v37 hinv32 s32 v37
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fite s33 v14 v19 v38 _ _ _ hinv33 h64 (hG.rem hrem) h_v14 h_v19 h_v38 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying dropping h_v14 h_v19 h_v38 hinv33 s33 v14 v19 v38
  case_done hinv34 hG with h_v39 in EoCases.__bv_mk_bitblast_step.case_14 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_15_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_15_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_15
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_15
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvurem.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_15
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_and.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 h_v9 dropping hinv4 s4
  store_step with ih.eo__24bv_5fbitwidth s5 v10 _ hinv5 h64 (hG.rem hrem) h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 h_v9 dropping h_v10 hinv5 s5 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v12 (by rw [he_v12]; rfl) h_v8 h_v9 h_v11 hinv6 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 h_v9 he_v12 hinv6 e_v12 s6 v11 v8 v9
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s7 v2 v12 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v12 hinv7 s7 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v7 h_v13 hinv8 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v13 h_v7 he_v14 hinv8 e_v14 s8 v13 v7
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s9 e_v15 (by rw [he_v15]; exact empty_args) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v14 dropping he_v15 hinv9 e_v15 s9
  store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 dropping hinv10 s10
  store_step with ih.eo__24eo_5ftypeof s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 h_v16 dropping hinv11 s11
  store_step with ih.eo__24bv_5fbitwidth s12 v17 _ hinv12 h64 (hG.rem hrem) h_v17 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v14 h_v15 h_v16 dropping h_v17 hinv12 s12 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v19 (by rw [he_v19]; rfl) h_v15 h_v16 h_v18 hinv13 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v14 dropping h_v15 h_v16 h_v18 he_v19 hinv13 e_v19 s13 v15 v16 v18
  store_step with ih.eo__24eo_5ftypeof s14 v5 _ hinv14 h64 (hG.rem hrem) h_v5 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping hinv14 s14
  store_step with ih.eo__24bv_5fbitwidth s15 v20 _ hinv15 h64 (hG.rem hrem) h_v20 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v20 hinv15 s15 v20
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_is_neg s16 e_v22 (by rw [he_v22]; rfl) h_v21 hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v21 he_v22 hinv16 e_v22 s16 v21
  store_step with Store.literal_boolean_spec s17 false hinv17 h64 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v22 dropping hinv17 s17
  have h_req_v31 := (show requires_3_eo__24bv_5fmk_5fbitblast_5fstep s18 v22 v23 v5 ⦃ r s' => s'.Inv ∧ s18.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_3_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s18
    req_same v22 v23 with h_v22 h_v23 using hinv18 hG
    req_stuck h_v22 as hq_v22 using hinv18 hG
    step as ⟨e_v24, he_v24⟩
    store_step with CtorSpec.eo__40_40TypedList_2econs.construct s18 e_v24 (by rw [he_v24]; exact empty_args) hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v22 h_v23 he_v24 hinv18 e_v24 s18 v22 v23
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s19 0#u32 (0) (by scalar_tac) hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 dropping hinv19 s19
    store_step with ih.eo__24eo_5ftypeof s20 v5 _ hinv20 h64 (hG.rem hrem) h_v5 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v25 dropping hinv20 s20
    store_step with ih.eo__24bv_5fbitwidth s21 v26 _ hinv21 h64 (hG.rem hrem) h_v26 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v24 h_v25 dropping h_v26 hinv21 s21 v26
    step as ⟨e_v28, he_v28⟩
    store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v28 (by rw [he_v28]; rfl) h_v24 h_v25 h_v27 hinv22 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v24 h_v25 h_v27 he_v28 hinv22 e_v28 s22 v24 v25 v27
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 h_v28 dropping hinv23 s23
    store_step with ih.eo__24iota_5frec s24 v28 v29 _ _ hinv24 h64 (hG.rem hrem) h_v28 h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_v28 h_v29 hinv24 s24 v28 v29
    req_done hinv25 hG with h_v30 using hq_v22)
  store_step with h_req_v31 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v14 h_v19 dropping h_req_v31 h_v22 h_v23 hinv18 s18 v22 v23
  store_step with ih.eo__24bv_5fdiv_5fmod_5fimpl s26 v5 v2 v19 v31 _ _ _ _ hinv26 h64 (hG.rem hrem) h_v5 h_v2 h_v19 h_v31 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v5 h_v14 dropping h_v19 h_v2 h_v31 hinv26 s26 v19 v2 v31
  store_step with ih.eo__24pair_5fsecond s27 v32 _ hinv27 h64 (hG.rem hrem) h_v32 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v5 h_v14 dropping h_v32 hinv27 s27 v32
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fite s28 v14 v5 v33 _ _ _ hinv28 h64 (hG.rem hrem) h_v14 h_v5 h_v33 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying dropping h_v14 h_v33 h_v5 hinv28 s28 v14 v33 v5
  case_done hinv29 hG with h_v34 in EoCases.__bv_mk_bitblast_step.case_15 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_16_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_16_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_16 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_16 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_16_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_16
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_16
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvsub.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_16
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_not.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with ih.eo__24bv_5fbitblast_5fapply_5funary s2 v7 v2 _ _ hinv2 h64 (hG.rem hrem) h_v7 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v7 hinv2 s2 v2 v7
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v5 h_v8 dropping hinv3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s4 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v5 h_v8 h_v9 dropping hinv4 s4
  store_step with ih.eo__24bv_5fripple_5fcarry_5fadder_5f2 s5 v5 v8 v9 v10 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v5 h_v8 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v5 h_v8 h_v9 hinv5 s5 v10 v5 v8 v9
  store_step with ih.eo__24pair_5fsecond s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 hinv6 s6 v11
  case_done hinv7 hG with h_v12 in EoCases.__bv_mk_bitblast_step.case_16 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_17_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_17_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_17 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_17 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_17_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_17
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_bvneg.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_17
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_not.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  store_step with ih.eo__24bv_5fbitblast_5fapply_5funary s2 v4 v2 _ _ hinv2 h64 (hG.rem hrem) h_v4 h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 hinv2 s2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s3 e_v6 (by rw [he_v6]; exact empty_args) hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v5 dropping he_v6 hinv3 e_v6 s3
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping hinv4 s4
  store_step with ih.eo__24eo_5ftypeof s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v5 h_v6 h_v7 dropping h_v2 hinv5 s5 v2
  store_step with ih.eo__24bv_5fbitwidth s6 v8 _ hinv6 h64 (hG.rem hrem) h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v5 h_v6 h_v7 dropping h_v8 hinv6 s6 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v10 (by rw [he_v10]; rfl) h_v6 h_v7 h_v9 hinv7 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v5 dropping h_v6 h_v7 h_v9 he_v10 hinv7 e_v10 s7 v6 v7 v9
  store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v5 h_v10 dropping hinv8 s8
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s9 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v5 h_v10 h_v11 dropping hinv9 s9
  store_step with ih.eo__24bv_5fripple_5fcarry_5fadder_5f2 s10 v5 v10 v11 v12 _ _ _ _ hinv10 h64 (hG.rem hrem) h_v5 h_v10 h_v11 h_v12 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 h_v5 hinv10 s10 v10 v11 v12 v5
  store_step with ih.eo__24pair_5fsecond s11 v13 _ hinv11 h64 (hG.rem hrem) h_v13 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying dropping h_v13 hinv11 s11 v13
  case_done hinv12 hG with h_v14 in EoCases.__bv_mk_bitblast_step.case_17 using hn_a0 hn_v1 hn_v2

theorem case_18_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_18_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_18 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_18 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_18_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_18
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_18
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_18
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_bvite.construct s e_v9 (by rw [he_v9]; exact empty_args) hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 he_v9 e_v9 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_18
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fite s1 v8 v5 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_v8 h_v5 h_v2 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying dropping h_v2 h_v5 h_v7 h_v8 h_v9 hinv1 s1 v2 v5 v7 v8 v9
  case_done hinv2 hG with h_v10 in EoCases.__bv_mk_bitblast_step.case_18 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 3420000 in
theorem case_19_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_19_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_19 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_19_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_19
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_19
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvashr.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_19
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_to_bin s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v12 hinv7 s7 v12
  store_step with ih.eo__24eo_5ftypeof s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping hinv8 s8
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping h_v14 hinv9 s9 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_to_bin s10 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v13 h_v15 he_v16 hinv10 e_v16 s10 v13 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_len s11 e_v17 (by rw [he_v17]; rfl) h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v16 he_v17 hinv11 e_v17 s11 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_is_neg s12 e_v18 (by rw [he_v18]; rfl) h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v17 he_v18 hinv12 e_v18 s12 v17
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v11 h_v18 dropping hinv13 s13
  have h_req_v31 := (show requires_7_eo__24bv_5fmk_5fbitblast_5fstep s14 v18 v19 v5 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_7_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    req_same v18 v19 with h_v18 h_v19 using hinv14 hG
    req_stuck h_v18 as hq_v18 using hinv14 hG
    step as ⟨e_v20, he_v20⟩
    store_step with CtorSpec.eo__40_40TypedList_2econs.construct s14 e_v20 (by rw [he_v20]; exact empty_args) hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 dropping hinv15 s15
    store_step with ih.eo__24eo_5ftypeof s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping hinv16 s16
    store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v22 hinv17 s17 v22
    store_step with ih.eo__24eo_5ftypeof s18 v5 _ hinv18 h64 (hG.rem hrem) h_v5 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping hinv18 s18
    store_step with ih.eo__24bv_5fbitwidth s19 v24 _ hinv19 h64 (hG.rem hrem) h_v24 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping h_v24 hinv19 s19 v24
    step as ⟨e_v26, he_v26⟩
    store_step with Store.builtin_spec_to_bin s20 e_v26 (by rw [he_v26]; rfl) h_v23 h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v23 h_v25 he_v26 hinv20 e_v26 s20 v23 v25
    step as ⟨e_v27, he_v27⟩
    store_step with Store.builtin_spec_len s21 e_v27 (by rw [he_v27]; rfl) h_v26 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v26 he_v27 hinv21 e_v27 s21 v26
    step as ⟨e_v28, he_v28⟩
    store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v28 (by rw [he_v28]; rfl) h_v20 h_v21 h_v27 hinv22 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v20 h_v21 h_v27 he_v28 hinv22 e_v28 s22 v20 v21 v27
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v11 h_v28 dropping hinv23 s23
    store_step with ih.eo__24iota_5frec s24 v28 v29 _ _ hinv24 h64 (hG.rem hrem) h_v28 h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v28 h_v29 hinv24 s24 v28 v29
    req_done hinv25 hG with h_v30 using hq_v18)
  store_step with h_req_v31 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_req_v31 h_v18 h_v19 hinv14 s14 v18 v19
  store_step with ih.eo__24bv_5fconst_5fto_5fbitlist_5frec s26 v11 v31 _ _ hinv26 h64 (hG.rem hrem) h_v11 h_v31 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v31 hinv26 s26 v11 v31
  store_step with Store.literal_boolean_spec s27 false hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v32 dropping hinv27 s27
  store_step with ih.eo__24bv_5fbitblast_5fult s28 v2 v32 v33 _ _ _ hinv28 h64 (hG.rem hrem) h_v2 h_v32 h_v33 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 h_v33 hinv28 s28 v32 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping hinv29 s29
  store_step with ih.eo__24eo_5ftypeof s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping hinv30 s30
  store_step with ih.eo__24bv_5fbitwidth s31 v36 _ hinv31 h64 (hG.rem hrem) h_v36 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v36 hinv31 s31 v36
  step as ⟨e_v38, he_v38⟩
  store_step with Store.builtin_spec_is_z s32 e_v38 (by rw [he_v38]; rfl) h_v37 hinv32 h64 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v37 he_v38 hinv32 e_v38 s32 v37
  have h_ite_v70 := (show if_11_eo__24bv_5fmk_5fbitblast_5fstep s33 v38 v5 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_11_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s33
    rcases Store.boolean_value_term h_v38 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
    · ite_branch hbv_39
      store_step with ih.eo__24eo_5ftypeof s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 v38
      store_step with ih.eo__24bv_5fbitwidth s34 v39 _ hinv34 h64 (hG.rem hrem) h_v39 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v39 v39
      step as ⟨e_v41, he_v41⟩
      store_step with Store.builtin_spec_is_neg s35 e_v41 (by rw [he_v41]; rfl) h_v40 hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v40 he_v41 e_v41 v40
      have h_ite_v65 := (show if_10_eo__24bv_5fmk_5fbitblast_5fstep s36 v41 v5 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_10_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v41 with ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩
        · ite_branch hbv_42
          store_step with Store.literal_boolean_spec s36 false hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          ite_done hinv37 hG with (eo_ite_true_rep _ hx_42 h_v42)
        · ite_branch hbv_42
          store_step with ih.eo__24eo_5ftypeof s36 v5 _ hinv36 h64 (hG.rem hrem) h_v5 as ⟨v43, s37, hinv37, h_v43⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          store_step with ih.eo__24bv_5fbitwidth s37 v43 _ hinv37 h64 (hG.rem hrem) h_v43 as ⟨v44, s38, hinv38, h_v44⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v43 v43
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s38 2#u32 (2) (by scalar_tac) hinv38 h64 as ⟨v45, s39, hinv39, h_v45⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping
          store_step with ih.eo__24eo_5ftypeof s39 v5 _ hinv39 h64 (hG.rem hrem) h_v5 as ⟨v46, s40, hinv40, h_v46⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping
          store_step with ih.eo__24bv_5fbitwidth s40 v46 _ hinv40 h64 (hG.rem hrem) h_v46 as ⟨v47, s41, hinv41, h_v47⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v46 v46
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_is_z s41 e_v48 (by rw [he_v48]; rfl) h_v47 hinv41 h64 as ⟨v48, s42, hinv42, h_v48⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v47 he_v48 e_v48 v47
          have h_ite_v62 := (show if_9_eo__24bv_5fmk_5fbitblast_5fstep s42 v48 v5 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_9_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v48 with ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩
            · ite_branch hbv_49
              store_step with ih.eo__24eo_5ftypeof s42 v5 _ hinv42 h64 (hG.rem hrem) h_v5 as ⟨v49, s43, hinv43, h_v49⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 v48
              store_step with ih.eo__24bv_5fbitwidth s43 v49 _ hinv43 h64 (hG.rem hrem) h_v49 as ⟨v50, s44, hinv44, h_v50⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v49 v49
              step as ⟨e_v51, he_v51⟩
              store_step with Store.builtin_spec_is_neg s44 e_v51 (by rw [he_v51]; rfl) h_v50 hinv44 h64 as ⟨v51, s45, hinv45, h_v51⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v50 he_v51 e_v51 v50
              have h_ite_v57 := (show if_8_eo__24bv_5fmk_5fbitblast_5fstep s45 v51 v5 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_8_eo__24bv_5fmk_5fbitblast_5fstep
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s45
                rcases Store.boolean_value_term h_v51 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v52, s46, hinv46, h_v52⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  ite_done hinv46 hG with (eo_ite_true_rep _ hx_52 h_v52)
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 2#u32 (2) (by scalar_tac) hinv45 h64 as ⟨v53, s46, hinv46, h_v53⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  store_step with ih.eo__24eo_5ftypeof s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v54, s47, hinv47, h_v54⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping
                  store_step with ih.eo__24bv_5fbitwidth s47 v54 _ hinv47 h64 (hG.rem hrem) h_v54 as ⟨v55, s48, hinv48, h_v55⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping h_v54 v54
                  step as ⟨e_v56, he_v56⟩
                  store_step with Store.builtin_spec_log s48 e_v56 (by rw [he_v56]; rfl) h_v53 h_v55 hinv48 h64 as ⟨v56, s49, hinv49, h_v56⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v53 h_v55 he_v56 hinv48 e_v56 s48 v53 v55
                  ite_done hinv49 hG with (eo_ite_false_rep _ hx_52 h_v56)
                · ite_branch hbv_52
                  ite_stuck hinv45 hG with hx_52)
              store_step with h_ite_v57 as ⟨v57, s46, hinv46, h_v57⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v57 h_v51 v51
              ite_done hinv46 hG with (eo_ite_true_rep _ hx_49 h_v57)
            · ite_branch hbv_49
              step as ⟨e_v58, he_v58⟩
              store_step with CtorSpec.eo_int_2elog2.construct s42 e_v58 (by rw [he_v58]; exact empty_args) hinv42 h64 as ⟨v58, s43, hinv43, h_v58⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 he_v58 e_v58 v48
              store_step with ih.eo__24eo_5ftypeof s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v59, s44, hinv44, h_v59⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping
              store_step with ih.eo__24bv_5fbitwidth s44 v59 _ hinv44 h64 (hG.rem hrem) h_v59 as ⟨v60, s45, hinv45, h_v60⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping h_v59 v59
              store_step with Store.apply_mk_rep s45 v58 v60 _ _ hinv45 h64 h_v58 h_v60 as ⟨v61, s46, hinv46, h_v61⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v58 h_v60 v58 v60
              ite_done hinv46 hG with (eo_ite_false_rep _ hx_49 h_v61)
            · ite_branch hbv_49
              ite_stuck hinv42 hG with hx_49)
          store_step with h_ite_v62 as ⟨v62, s43, hinv43, h_v62⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v62 h_v48 v48
          step as ⟨e_v63, he_v63⟩
          store_step with Store.builtin_spec_pow s43 e_v63 (by rw [he_v63]; rfl) h_v45 h_v62 hinv43 h64 as ⟨v63, s44, hinv44, h_v63⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping h_v45 h_v62 he_v63 e_v63 v45 v62
          step as ⟨e_v64, he_v64⟩
          store_step with Store.builtin_spec_eq s44 e_v64 (by rw [he_v64]; rfl) h_v44 h_v63 hinv44 h64 as ⟨v64, s45, hinv45, h_v64⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v44 h_v63 he_v64 e_v64 v44 v63
          ite_done hinv45 hG with (eo_ite_false_rep _ hx_42 h_v64)
        · ite_branch hbv_42
          ite_stuck hinv36 hG with hx_42)
      store_step with h_ite_v65 as ⟨v65, s37, hinv37, h_v65⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v65 h_v41 v41
      ite_done hinv37 hG with (eo_ite_true_rep _ hx_39 h_v65)
    · ite_branch hbv_39
      step as ⟨e_v66, he_v66⟩
      store_step with CtorSpec.eo_int_2eispow2.construct s33 e_v66 (by rw [he_v66]; exact empty_args) hinv33 h64 as ⟨v66, s34, hinv34, h_v66⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 he_v66 e_v66 v38
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v67, s35, hinv35, h_v67⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping
      store_step with ih.eo__24bv_5fbitwidth s35 v67 _ hinv35 h64 (hG.rem hrem) h_v67 as ⟨v68, s36, hinv36, h_v68⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping h_v67 v67
      store_step with Store.apply_mk_rep s36 v66 v68 _ _ hinv36 h64 h_v66 h_v68 as ⟨v69, s37, hinv37, h_v69⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v66 h_v68 v66 v68
      ite_done hinv37 hG with (eo_ite_false_rep _ hx_39 h_v69)
    · ite_branch hbv_39
      ite_stuck hinv33 hG with hx_39)
  store_step with h_ite_v70 as ⟨v70, s34, hinv34, h_v70⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v70 h_v38 hinv33 s33 v38
  have h_ite_v107 := (show if_16_eo__24bv_5fmk_5fbitblast_5fstep s34 v70 v5 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_16_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s34
    rcases Store.boolean_value_term h_v70 with ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v71, s35, hinv35, h_v71⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v71 _ hinv35 h64 (hG.rem hrem) h_v71 as ⟨v72, s36, hinv36, h_v72⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v71 v71
      step as ⟨e_v73, he_v73⟩
      store_step with Store.builtin_spec_is_z s36 e_v73 (by rw [he_v73]; rfl) h_v72 hinv36 h64 as ⟨v73, s37, hinv37, h_v73⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v72 he_v73 e_v73 v72
      have h_ite_v87 := (show if_13_eo__24bv_5fmk_5fbitblast_5fstep s37 v73 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_13_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v73 with ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩
        · ite_branch hbv_74
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v74, s38, hinv38, h_v74⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 v73
          store_step with ih.eo__24bv_5fbitwidth s38 v74 _ hinv38 h64 (hG.rem hrem) h_v74 as ⟨v75, s39, hinv39, h_v75⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v74 v74
          step as ⟨e_v76, he_v76⟩
          store_step with Store.builtin_spec_is_neg s39 e_v76 (by rw [he_v76]; rfl) h_v75 hinv39 h64 as ⟨v76, s40, hinv40, h_v76⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v75 he_v76 e_v76 v75
          have h_ite_v82 := (show if_12_eo__24bv_5fmk_5fbitblast_5fstep s40 v76 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_12_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v76 with ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v77, s41, hinv41, h_v77⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_77 h_v77)
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v78, s41, hinv41, h_v78⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v79, s42, hinv42, h_v79⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v79 _ hinv42 h64 (hG.rem hrem) h_v79 as ⟨v80, s43, hinv43, h_v80⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping h_v79 v79
              step as ⟨e_v81, he_v81⟩
              store_step with Store.builtin_spec_log s43 e_v81 (by rw [he_v81]; rfl) h_v78 h_v80 hinv43 h64 as ⟨v81, s44, hinv44, h_v81⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v78 h_v80 he_v81 e_v81 v78 v80
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_77 h_v81)
            · ite_branch hbv_77
              ite_stuck hinv40 hG with hx_77)
          store_step with h_ite_v82 as ⟨v82, s41, hinv41, h_v82⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v82 h_v76 v76
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_74 h_v82)
        · ite_branch hbv_74
          step as ⟨e_v83, he_v83⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v83 (by rw [he_v83]; exact empty_args) hinv37 h64 as ⟨v83, s38, hinv38, h_v83⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 he_v83 e_v83 v73
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v84, s39, hinv39, h_v84⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v84 _ hinv39 h64 (hG.rem hrem) h_v84 as ⟨v85, s40, hinv40, h_v85⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping h_v84 v84
          store_step with Store.apply_mk_rep s40 v83 v85 _ _ hinv40 h64 h_v83 h_v85 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v83 h_v85 v83 v85
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_74 h_v86)
        · ite_branch hbv_74
          ite_stuck hinv37 hG with hx_74)
      store_step with h_ite_v87 as ⟨v87, s38, hinv38, h_v87⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v87 h_v73 v73
      ite_done hinv38 hG with (eo_ite_true_rep _ hx_71 h_v87)
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v88 _ hinv35 h64 (hG.rem hrem) h_v88 as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v88 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s36 e_v90 (by rw [he_v90]; rfl) h_v89 hinv36 h64 as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v104 := (show if_15_eo__24bv_5fmk_5fbitblast_5fstep s37 v90 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_15_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 v90
          store_step with ih.eo__24bv_5fbitwidth s38 v91 _ hinv38 h64 (hG.rem hrem) h_v91 as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v91 v91
          step as ⟨e_v93, he_v93⟩
          store_step with Store.builtin_spec_is_neg s39 e_v93 (by rw [he_v93]; rfl) h_v92 hinv39 h64 as ⟨v93, s40, hinv40, h_v93⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v92 he_v93 e_v93 v92
          have h_ite_v99 := (show if_14_eo__24bv_5fmk_5fbitblast_5fstep s40 v93 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_14_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v93 with ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v94, s41, hinv41, h_v94⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_94 h_v94)
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v96 _ hinv42 h64 (hG.rem hrem) h_v96 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping h_v96 v96
              step as ⟨e_v98, he_v98⟩
              store_step with Store.builtin_spec_log s43 e_v98 (by rw [he_v98]; rfl) h_v95 h_v97 hinv43 h64 as ⟨v98, s44, hinv44, h_v98⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v95 h_v97 he_v98 e_v98 v95 v97
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_94 h_v98)
            · ite_branch hbv_94
              ite_stuck hinv40 hG with hx_94)
          store_step with h_ite_v99 as ⟨v99, s41, hinv41, h_v99⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v99 h_v93 v93
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_91 h_v99)
        · ite_branch hbv_91
          step as ⟨e_v100, he_v100⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v100 (by rw [he_v100]; exact empty_args) hinv37 h64 as ⟨v100, s38, hinv38, h_v100⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 he_v100 e_v100 v90
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v101, s39, hinv39, h_v101⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v101 _ hinv39 h64 (hG.rem hrem) h_v101 as ⟨v102, s40, hinv40, h_v102⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping h_v101 v101
          store_step with Store.apply_mk_rep s40 v100 v102 _ _ hinv40 h64 h_v100 h_v102 as ⟨v103, s41, hinv41, h_v103⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v100 h_v102 v100 v102
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_91 h_v103)
        · ite_branch hbv_91
          ite_stuck hinv37 hG with hx_91)
      store_step with h_ite_v104 as ⟨v104, s38, hinv38, h_v104⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v104 h_v90 v90
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s38 1#u32 (1) (by scalar_tac) hinv38 h64 as ⟨v105, s39, hinv39, h_v105⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v104 dropping
      step as ⟨e_v106, he_v106⟩
      store_step with Store.builtin_spec_add s39 e_v106 (by rw [he_v106]; rfl) h_v104 h_v105 hinv39 h64 as ⟨v106, s40, hinv40, h_v106⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v104 h_v105 he_v106 e_v106 v104 v105
      ite_done hinv40 hG with (eo_ite_false_rep _ hx_71 h_v106)
    · ite_branch hbv_71
      ite_stuck hinv34 hG with hx_71)
  store_step with h_ite_v107 as ⟨v107, s35, hinv35, h_v107⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v107 h_v70 hinv34 s34 v70
  step as ⟨e_v108, he_v108⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s35 e_v108 (by rw [he_v108]; exact empty_args) hinv35 h64 as ⟨v108, s36, hinv36, h_v108⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v107 dropping he_v108 hinv35 e_v108 s35
  step as ⟨e_v109, he_v109⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s36 e_v109 (by rw [he_v109]; rfl) h_v108 h_v5 hinv36 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v109, s37, hinv37, h_v109⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v107 dropping h_v108 he_v109 hinv36 e_v109 s36 v108
  store_step with ih.eo__24bv_5fbitblast_5fhead s37 v109 _ hinv37 h64 (hG.rem hrem) h_v109 as ⟨v110, s38, hinv38, h_v110⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v107 dropping h_v109 hinv37 s37 v109
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s38 v5 v2 v35 v107 v110 _ _ _ _ _ hinv38 h64 (hG.rem hrem) h_v5 h_v2 h_v35 h_v107 h_v110 as ⟨v111, s39, hinv39, h_v111⟩ growing hG carrying h_v5 h_v34 dropping h_v107 h_v110 h_v2 h_v35 hinv38 s38 v107 v110 v2 v35
  step as ⟨e_v112, he_v112⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s39 e_v112 (by rw [he_v112]; exact empty_args) hinv39 h64 as ⟨v112, s40, hinv40, h_v112⟩ growing hG carrying h_v5 h_v34 h_v111 dropping he_v112 hinv39 e_v112 s39
  step as ⟨e_v113, he_v113⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s40 e_v113 (by rw [he_v113]; exact empty_args) hinv40 h64 as ⟨v113, s41, hinv41, h_v113⟩ growing hG carrying h_v5 h_v34 h_v111 h_v112 dropping he_v113 hinv40 e_v113 s40
  step as ⟨e_v114, he_v114⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s41 e_v114 (by rw [he_v114]; rfl) h_v113 h_v5 hinv41 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v114, s42, hinv42, h_v114⟩ growing hG carrying h_v5 h_v34 h_v111 h_v112 dropping h_v113 he_v114 hinv41 e_v114 s41 v113
  store_step with ih.eo__24bv_5fbitblast_5fhead s42 v114 _ hinv42 h64 (hG.rem hrem) h_v114 as ⟨v115, s43, hinv43, h_v115⟩ growing hG carrying h_v5 h_v34 h_v111 h_v112 dropping h_v114 hinv42 s42 v114
  store_step with ih.eo__24eo_5ftypeof s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v116, s44, hinv44, h_v116⟩ growing hG carrying h_v34 h_v111 h_v112 h_v115 dropping h_v5 hinv43 s43 v5
  store_step with ih.eo__24bv_5fbitwidth s44 v116 _ hinv44 h64 (hG.rem hrem) h_v116 as ⟨v117, s45, hinv45, h_v117⟩ growing hG carrying h_v34 h_v111 h_v112 h_v115 dropping h_v116 hinv44 s44 v116
  step as ⟨e_v118, he_v118⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v118 (by rw [he_v118]; rfl) h_v112 h_v115 h_v117 hinv45 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v118, s46, hinv46, h_v118⟩ growing hG carrying h_v34 h_v111 dropping h_v112 h_v115 h_v117 he_v118 hinv45 e_v118 s45 v112 v115 v117
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fite s46 v34 v111 v118 _ _ _ hinv46 h64 (hG.rem hrem) h_v34 h_v111 h_v118 as ⟨v119, s47, hinv47, h_v119⟩ growing hG carrying dropping h_v111 h_v118 h_v34 hinv46 s46 v111 v118 v34
  case_done hinv47 hG with h_v119 in EoCases.__bv_mk_bitblast_step.case_19 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 3300000 in
theorem case_20_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_20_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_20 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_20 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_20_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_20
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_20
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvlshr.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_20
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_to_bin s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v12 hinv7 s7 v12
  store_step with ih.eo__24eo_5ftypeof s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping hinv8 s8
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping h_v14 hinv9 s9 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_to_bin s10 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v13 h_v15 he_v16 hinv10 e_v16 s10 v13 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_len s11 e_v17 (by rw [he_v17]; rfl) h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v16 he_v17 hinv11 e_v17 s11 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_is_neg s12 e_v18 (by rw [he_v18]; rfl) h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v17 he_v18 hinv12 e_v18 s12 v17
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v11 h_v18 dropping hinv13 s13
  have h_req_v31 := (show requires_20_eo__24bv_5fmk_5fbitblast_5fstep s14 v18 v19 v5 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_20_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    req_same v18 v19 with h_v18 h_v19 using hinv14 hG
    req_stuck h_v18 as hq_v18 using hinv14 hG
    step as ⟨e_v20, he_v20⟩
    store_step with CtorSpec.eo__40_40TypedList_2econs.construct s14 e_v20 (by rw [he_v20]; exact empty_args) hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 dropping hinv15 s15
    store_step with ih.eo__24eo_5ftypeof s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping hinv16 s16
    store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v22 hinv17 s17 v22
    store_step with ih.eo__24eo_5ftypeof s18 v5 _ hinv18 h64 (hG.rem hrem) h_v5 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping hinv18 s18
    store_step with ih.eo__24bv_5fbitwidth s19 v24 _ hinv19 h64 (hG.rem hrem) h_v24 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping h_v24 hinv19 s19 v24
    step as ⟨e_v26, he_v26⟩
    store_step with Store.builtin_spec_to_bin s20 e_v26 (by rw [he_v26]; rfl) h_v23 h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v23 h_v25 he_v26 hinv20 e_v26 s20 v23 v25
    step as ⟨e_v27, he_v27⟩
    store_step with Store.builtin_spec_len s21 e_v27 (by rw [he_v27]; rfl) h_v26 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v26 he_v27 hinv21 e_v27 s21 v26
    step as ⟨e_v28, he_v28⟩
    store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v28 (by rw [he_v28]; rfl) h_v20 h_v21 h_v27 hinv22 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v20 h_v21 h_v27 he_v28 hinv22 e_v28 s22 v20 v21 v27
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v11 h_v28 dropping hinv23 s23
    store_step with ih.eo__24iota_5frec s24 v28 v29 _ _ hinv24 h64 (hG.rem hrem) h_v28 h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v28 h_v29 hinv24 s24 v28 v29
    req_done hinv25 hG with h_v30 using hq_v18)
  store_step with h_req_v31 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_req_v31 h_v18 h_v19 hinv14 s14 v18 v19
  store_step with ih.eo__24bv_5fconst_5fto_5fbitlist_5frec s26 v11 v31 _ _ hinv26 h64 (hG.rem hrem) h_v11 h_v31 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v31 hinv26 s26 v11 v31
  store_step with Store.literal_boolean_spec s27 false hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v32 dropping hinv27 s27
  store_step with ih.eo__24bv_5fbitblast_5fult s28 v2 v32 v33 _ _ _ hinv28 h64 (hG.rem hrem) h_v2 h_v32 h_v33 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 h_v33 hinv28 s28 v32 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping hinv29 s29
  store_step with ih.eo__24eo_5ftypeof s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping hinv30 s30
  store_step with ih.eo__24bv_5fbitwidth s31 v36 _ hinv31 h64 (hG.rem hrem) h_v36 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v36 hinv31 s31 v36
  step as ⟨e_v38, he_v38⟩
  store_step with Store.builtin_spec_is_z s32 e_v38 (by rw [he_v38]; rfl) h_v37 hinv32 h64 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v37 he_v38 hinv32 e_v38 s32 v37
  have h_ite_v70 := (show if_24_eo__24bv_5fmk_5fbitblast_5fstep s33 v38 v5 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_24_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s33
    rcases Store.boolean_value_term h_v38 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
    · ite_branch hbv_39
      store_step with ih.eo__24eo_5ftypeof s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 v38
      store_step with ih.eo__24bv_5fbitwidth s34 v39 _ hinv34 h64 (hG.rem hrem) h_v39 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v39 v39
      step as ⟨e_v41, he_v41⟩
      store_step with Store.builtin_spec_is_neg s35 e_v41 (by rw [he_v41]; rfl) h_v40 hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v40 he_v41 e_v41 v40
      have h_ite_v65 := (show if_23_eo__24bv_5fmk_5fbitblast_5fstep s36 v41 v5 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_23_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v41 with ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩
        · ite_branch hbv_42
          store_step with Store.literal_boolean_spec s36 false hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          ite_done hinv37 hG with (eo_ite_true_rep _ hx_42 h_v42)
        · ite_branch hbv_42
          store_step with ih.eo__24eo_5ftypeof s36 v5 _ hinv36 h64 (hG.rem hrem) h_v5 as ⟨v43, s37, hinv37, h_v43⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          store_step with ih.eo__24bv_5fbitwidth s37 v43 _ hinv37 h64 (hG.rem hrem) h_v43 as ⟨v44, s38, hinv38, h_v44⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v43 v43
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s38 2#u32 (2) (by scalar_tac) hinv38 h64 as ⟨v45, s39, hinv39, h_v45⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping
          store_step with ih.eo__24eo_5ftypeof s39 v5 _ hinv39 h64 (hG.rem hrem) h_v5 as ⟨v46, s40, hinv40, h_v46⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping
          store_step with ih.eo__24bv_5fbitwidth s40 v46 _ hinv40 h64 (hG.rem hrem) h_v46 as ⟨v47, s41, hinv41, h_v47⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v46 v46
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_is_z s41 e_v48 (by rw [he_v48]; rfl) h_v47 hinv41 h64 as ⟨v48, s42, hinv42, h_v48⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v47 he_v48 e_v48 v47
          have h_ite_v62 := (show if_22_eo__24bv_5fmk_5fbitblast_5fstep s42 v48 v5 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_22_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v48 with ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩
            · ite_branch hbv_49
              store_step with ih.eo__24eo_5ftypeof s42 v5 _ hinv42 h64 (hG.rem hrem) h_v5 as ⟨v49, s43, hinv43, h_v49⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 v48
              store_step with ih.eo__24bv_5fbitwidth s43 v49 _ hinv43 h64 (hG.rem hrem) h_v49 as ⟨v50, s44, hinv44, h_v50⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v49 v49
              step as ⟨e_v51, he_v51⟩
              store_step with Store.builtin_spec_is_neg s44 e_v51 (by rw [he_v51]; rfl) h_v50 hinv44 h64 as ⟨v51, s45, hinv45, h_v51⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v50 he_v51 e_v51 v50
              have h_ite_v57 := (show if_21_eo__24bv_5fmk_5fbitblast_5fstep s45 v51 v5 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_21_eo__24bv_5fmk_5fbitblast_5fstep
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s45
                rcases Store.boolean_value_term h_v51 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v52, s46, hinv46, h_v52⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  ite_done hinv46 hG with (eo_ite_true_rep _ hx_52 h_v52)
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 2#u32 (2) (by scalar_tac) hinv45 h64 as ⟨v53, s46, hinv46, h_v53⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  store_step with ih.eo__24eo_5ftypeof s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v54, s47, hinv47, h_v54⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping
                  store_step with ih.eo__24bv_5fbitwidth s47 v54 _ hinv47 h64 (hG.rem hrem) h_v54 as ⟨v55, s48, hinv48, h_v55⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping h_v54 hinv47 s47 v54
                  step as ⟨e_v56, he_v56⟩
                  store_step with Store.builtin_spec_log s48 e_v56 (by rw [he_v56]; rfl) h_v53 h_v55 hinv48 h64 as ⟨v56, s49, hinv49, h_v56⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v53 h_v55 he_v56 hinv48 e_v56 s48 v53 v55
                  ite_done hinv49 hG with (eo_ite_false_rep _ hx_52 h_v56)
                · ite_branch hbv_52
                  ite_stuck hinv45 hG with hx_52)
              store_step with h_ite_v57 as ⟨v57, s46, hinv46, h_v57⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v57 h_v51 v51
              ite_done hinv46 hG with (eo_ite_true_rep _ hx_49 h_v57)
            · ite_branch hbv_49
              step as ⟨e_v58, he_v58⟩
              store_step with CtorSpec.eo_int_2elog2.construct s42 e_v58 (by rw [he_v58]; exact empty_args) hinv42 h64 as ⟨v58, s43, hinv43, h_v58⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 he_v58 e_v58 v48
              store_step with ih.eo__24eo_5ftypeof s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v59, s44, hinv44, h_v59⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping
              store_step with ih.eo__24bv_5fbitwidth s44 v59 _ hinv44 h64 (hG.rem hrem) h_v59 as ⟨v60, s45, hinv45, h_v60⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping h_v59 v59
              store_step with Store.apply_mk_rep s45 v58 v60 _ _ hinv45 h64 h_v58 h_v60 as ⟨v61, s46, hinv46, h_v61⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v58 h_v60 v58 v60
              ite_done hinv46 hG with (eo_ite_false_rep _ hx_49 h_v61)
            · ite_branch hbv_49
              ite_stuck hinv42 hG with hx_49)
          store_step with h_ite_v62 as ⟨v62, s43, hinv43, h_v62⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v62 h_v48 v48
          step as ⟨e_v63, he_v63⟩
          store_step with Store.builtin_spec_pow s43 e_v63 (by rw [he_v63]; rfl) h_v45 h_v62 hinv43 h64 as ⟨v63, s44, hinv44, h_v63⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping h_v45 h_v62 he_v63 e_v63 v45 v62
          step as ⟨e_v64, he_v64⟩
          store_step with Store.builtin_spec_eq s44 e_v64 (by rw [he_v64]; rfl) h_v44 h_v63 hinv44 h64 as ⟨v64, s45, hinv45, h_v64⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v44 h_v63 he_v64 e_v64 v44 v63
          ite_done hinv45 hG with (eo_ite_false_rep _ hx_42 h_v64)
        · ite_branch hbv_42
          ite_stuck hinv36 hG with hx_42)
      store_step with h_ite_v65 as ⟨v65, s37, hinv37, h_v65⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v65 h_v41 v41
      ite_done hinv37 hG with (eo_ite_true_rep _ hx_39 h_v65)
    · ite_branch hbv_39
      step as ⟨e_v66, he_v66⟩
      store_step with CtorSpec.eo_int_2eispow2.construct s33 e_v66 (by rw [he_v66]; exact empty_args) hinv33 h64 as ⟨v66, s34, hinv34, h_v66⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 he_v66 e_v66 v38
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v67, s35, hinv35, h_v67⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping
      store_step with ih.eo__24bv_5fbitwidth s35 v67 _ hinv35 h64 (hG.rem hrem) h_v67 as ⟨v68, s36, hinv36, h_v68⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping h_v67 v67
      store_step with Store.apply_mk_rep s36 v66 v68 _ _ hinv36 h64 h_v66 h_v68 as ⟨v69, s37, hinv37, h_v69⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v66 h_v68 v66 v68
      ite_done hinv37 hG with (eo_ite_false_rep _ hx_39 h_v69)
    · ite_branch hbv_39
      ite_stuck hinv33 hG with hx_39)
  store_step with h_ite_v70 as ⟨v70, s34, hinv34, h_v70⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v70 h_v38 hinv33 s33 v38
  have h_ite_v107 := (show if_29_eo__24bv_5fmk_5fbitblast_5fstep s34 v70 v5 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_29_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s34
    rcases Store.boolean_value_term h_v70 with ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v71, s35, hinv35, h_v71⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v71 _ hinv35 h64 (hG.rem hrem) h_v71 as ⟨v72, s36, hinv36, h_v72⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v71 v71
      step as ⟨e_v73, he_v73⟩
      store_step with Store.builtin_spec_is_z s36 e_v73 (by rw [he_v73]; rfl) h_v72 hinv36 h64 as ⟨v73, s37, hinv37, h_v73⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v72 he_v73 e_v73 v72
      have h_ite_v87 := (show if_26_eo__24bv_5fmk_5fbitblast_5fstep s37 v73 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_26_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v73 with ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩
        · ite_branch hbv_74
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v74, s38, hinv38, h_v74⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 v73
          store_step with ih.eo__24bv_5fbitwidth s38 v74 _ hinv38 h64 (hG.rem hrem) h_v74 as ⟨v75, s39, hinv39, h_v75⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v74 v74
          step as ⟨e_v76, he_v76⟩
          store_step with Store.builtin_spec_is_neg s39 e_v76 (by rw [he_v76]; rfl) h_v75 hinv39 h64 as ⟨v76, s40, hinv40, h_v76⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v75 he_v76 e_v76 v75
          have h_ite_v82 := (show if_25_eo__24bv_5fmk_5fbitblast_5fstep s40 v76 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_25_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v76 with ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v77, s41, hinv41, h_v77⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_77 h_v77)
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v78, s41, hinv41, h_v78⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v79, s42, hinv42, h_v79⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v79 _ hinv42 h64 (hG.rem hrem) h_v79 as ⟨v80, s43, hinv43, h_v80⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping h_v79 v79
              step as ⟨e_v81, he_v81⟩
              store_step with Store.builtin_spec_log s43 e_v81 (by rw [he_v81]; rfl) h_v78 h_v80 hinv43 h64 as ⟨v81, s44, hinv44, h_v81⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v78 h_v80 he_v81 e_v81 v78 v80
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_77 h_v81)
            · ite_branch hbv_77
              ite_stuck hinv40 hG with hx_77)
          store_step with h_ite_v82 as ⟨v82, s41, hinv41, h_v82⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v82 h_v76 v76
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_74 h_v82)
        · ite_branch hbv_74
          step as ⟨e_v83, he_v83⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v83 (by rw [he_v83]; exact empty_args) hinv37 h64 as ⟨v83, s38, hinv38, h_v83⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 he_v83 e_v83 v73
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v84, s39, hinv39, h_v84⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v84 _ hinv39 h64 (hG.rem hrem) h_v84 as ⟨v85, s40, hinv40, h_v85⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping h_v84 v84
          store_step with Store.apply_mk_rep s40 v83 v85 _ _ hinv40 h64 h_v83 h_v85 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v83 h_v85 v83 v85
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_74 h_v86)
        · ite_branch hbv_74
          ite_stuck hinv37 hG with hx_74)
      store_step with h_ite_v87 as ⟨v87, s38, hinv38, h_v87⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v87 h_v73 v73
      ite_done hinv38 hG with (eo_ite_true_rep _ hx_71 h_v87)
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v88 _ hinv35 h64 (hG.rem hrem) h_v88 as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v88 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s36 e_v90 (by rw [he_v90]; rfl) h_v89 hinv36 h64 as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v104 := (show if_28_eo__24bv_5fmk_5fbitblast_5fstep s37 v90 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_28_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 v90
          store_step with ih.eo__24bv_5fbitwidth s38 v91 _ hinv38 h64 (hG.rem hrem) h_v91 as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v91 v91
          step as ⟨e_v93, he_v93⟩
          store_step with Store.builtin_spec_is_neg s39 e_v93 (by rw [he_v93]; rfl) h_v92 hinv39 h64 as ⟨v93, s40, hinv40, h_v93⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v92 he_v93 e_v93 v92
          have h_ite_v99 := (show if_27_eo__24bv_5fmk_5fbitblast_5fstep s40 v93 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_27_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v93 with ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v94, s41, hinv41, h_v94⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_94 h_v94)
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v96 _ hinv42 h64 (hG.rem hrem) h_v96 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping h_v96 v96
              step as ⟨e_v98, he_v98⟩
              store_step with Store.builtin_spec_log s43 e_v98 (by rw [he_v98]; rfl) h_v95 h_v97 hinv43 h64 as ⟨v98, s44, hinv44, h_v98⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v95 h_v97 he_v98 e_v98 v95 v97
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_94 h_v98)
            · ite_branch hbv_94
              ite_stuck hinv40 hG with hx_94)
          store_step with h_ite_v99 as ⟨v99, s41, hinv41, h_v99⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v99 h_v93 v93
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_91 h_v99)
        · ite_branch hbv_91
          step as ⟨e_v100, he_v100⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v100 (by rw [he_v100]; exact empty_args) hinv37 h64 as ⟨v100, s38, hinv38, h_v100⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 he_v100 e_v100 v90
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v101, s39, hinv39, h_v101⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v101 _ hinv39 h64 (hG.rem hrem) h_v101 as ⟨v102, s40, hinv40, h_v102⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping h_v101 v101
          store_step with Store.apply_mk_rep s40 v100 v102 _ _ hinv40 h64 h_v100 h_v102 as ⟨v103, s41, hinv41, h_v103⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v100 h_v102 v100 v102
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_91 h_v103)
        · ite_branch hbv_91
          ite_stuck hinv37 hG with hx_91)
      store_step with h_ite_v104 as ⟨v104, s38, hinv38, h_v104⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v104 h_v90 v90
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s38 1#u32 (1) (by scalar_tac) hinv38 h64 as ⟨v105, s39, hinv39, h_v105⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v104 dropping
      step as ⟨e_v106, he_v106⟩
      store_step with Store.builtin_spec_add s39 e_v106 (by rw [he_v106]; rfl) h_v104 h_v105 hinv39 h64 as ⟨v106, s40, hinv40, h_v106⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v104 h_v105 he_v106 e_v106 v104 v105
      ite_done hinv40 hG with (eo_ite_false_rep _ hx_71 h_v106)
    · ite_branch hbv_71
      ite_stuck hinv34 hG with hx_71)
  store_step with h_ite_v107 as ⟨v107, s35, hinv35, h_v107⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v107 h_v70 hinv34 s34 v70
  store_step with Store.literal_boolean_spec s35 false hinv35 h64 as ⟨v108, s36, hinv36, h_v108⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v107 dropping hinv35 s35
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s36 v5 v2 v35 v107 v108 _ _ _ _ _ hinv36 h64 (hG.rem hrem) h_v5 h_v2 h_v35 h_v107 h_v108 as ⟨v109, s37, hinv37, h_v109⟩ growing hG carrying h_v5 h_v34 dropping h_v107 h_v108 h_v2 h_v35 hinv36 s36 v107 v108 v2 v35
  step as ⟨e_v110, he_v110⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s37 e_v110 (by rw [he_v110]; exact empty_args) hinv37 h64 as ⟨v110, s38, hinv38, h_v110⟩ growing hG carrying h_v5 h_v34 h_v109 dropping he_v110 hinv37 e_v110 s37
  store_step with Store.literal_boolean_spec s38 false hinv38 h64 as ⟨v111, s39, hinv39, h_v111⟩ growing hG carrying h_v5 h_v34 h_v109 h_v110 dropping hinv38 s38
  store_step with ih.eo__24eo_5ftypeof s39 v5 _ hinv39 h64 (hG.rem hrem) h_v5 as ⟨v112, s40, hinv40, h_v112⟩ growing hG carrying h_v34 h_v109 h_v110 h_v111 dropping h_v5 hinv39 s39 v5
  store_step with ih.eo__24bv_5fbitwidth s40 v112 _ hinv40 h64 (hG.rem hrem) h_v112 as ⟨v113, s41, hinv41, h_v113⟩ growing hG carrying h_v34 h_v109 h_v110 h_v111 dropping h_v112 hinv40 s40 v112
  step as ⟨e_v114, he_v114⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v114 (by rw [he_v114]; rfl) h_v110 h_v111 h_v113 hinv41 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v114, s42, hinv42, h_v114⟩ growing hG carrying h_v34 h_v109 dropping h_v110 h_v111 h_v113 he_v114 hinv41 e_v114 s41 v110 v111 v113
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fite s42 v34 v109 v114 _ _ _ hinv42 h64 (hG.rem hrem) h_v34 h_v109 h_v114 as ⟨v115, s43, hinv43, h_v115⟩ growing hG carrying dropping h_v109 h_v114 h_v34 hinv42 s42 v109 v114 v34
  case_done hinv43 hG with h_v115 in EoCases.__bv_mk_bitblast_step.case_20 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 3270000 in
theorem case_21_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_21_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_21 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_21 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_21_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_21
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_21
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvshl.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_21
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_to_bin s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v12 hinv7 s7 v12
  store_step with ih.eo__24eo_5ftypeof s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping hinv8 s8
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v11 h_v13 dropping h_v14 hinv9 s9 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_to_bin s10 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v13 h_v15 he_v16 hinv10 e_v16 s10 v13 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_len s11 e_v17 (by rw [he_v17]; rfl) h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v16 he_v17 hinv11 e_v17 s11 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_is_neg s12 e_v18 (by rw [he_v18]; rfl) h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v17 he_v18 hinv12 e_v18 s12 v17
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v11 h_v18 dropping hinv13 s13
  have h_req_v31 := (show requires_32_eo__24bv_5fmk_5fbitblast_5fstep s14 v18 v19 v5 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_32_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s14
    req_same v18 v19 with h_v18 h_v19 using hinv14 hG
    req_stuck h_v18 as hq_v18 using hinv14 hG
    step as ⟨e_v20, he_v20⟩
    store_step with CtorSpec.eo__40_40TypedList_2econs.construct s14 e_v20 (by rw [he_v20]; exact empty_args) hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 dropping hinv15 s15
    store_step with ih.eo__24eo_5ftypeof s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping hinv16 s16
    store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v22 hinv17 s17 v22
    store_step with ih.eo__24eo_5ftypeof s18 v5 _ hinv18 h64 (hG.rem hrem) h_v5 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping hinv18 s18
    store_step with ih.eo__24bv_5fbitwidth s19 v24 _ hinv19 h64 (hG.rem hrem) h_v24 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 h_v23 dropping h_v24 hinv19 s19 v24
    step as ⟨e_v26, he_v26⟩
    store_step with Store.builtin_spec_to_bin s20 e_v26 (by rw [he_v26]; rfl) h_v23 h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v23 h_v25 he_v26 hinv20 e_v26 s20 v23 v25
    step as ⟨e_v27, he_v27⟩
    store_step with Store.builtin_spec_len s21 e_v27 (by rw [he_v27]; rfl) h_v26 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v11 h_v20 h_v21 dropping h_v26 he_v27 hinv21 e_v27 s21 v26
    step as ⟨e_v28, he_v28⟩
    store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v28 (by rw [he_v28]; rfl) h_v20 h_v21 h_v27 hinv22 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v20 h_v21 h_v27 he_v28 hinv22 e_v28 s22 v20 v21 v27
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by scalar_tac) hinv23 h64 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v11 h_v28 dropping hinv23 s23
    store_step with ih.eo__24iota_5frec s24 v28 v29 _ _ hinv24 h64 (hG.rem hrem) h_v28 h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_v28 h_v29 hinv24 s24 v28 v29
    req_done hinv25 hG with h_v30 using hq_v18)
  store_step with h_req_v31 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v11 dropping h_req_v31 h_v18 h_v19 hinv14 s14 v18 v19
  store_step with ih.eo__24bv_5fconst_5fto_5fbitlist_5frec s26 v11 v31 _ _ hinv26 h64 (hG.rem hrem) h_v11 h_v31 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v31 hinv26 s26 v11 v31
  store_step with Store.literal_boolean_spec s27 false hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v32 dropping hinv27 s27
  store_step with ih.eo__24bv_5fbitblast_5fult s28 v2 v32 v33 _ _ _ hinv28 h64 (hG.rem hrem) h_v2 h_v32 h_v33 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 h_v33 hinv28 s28 v32 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping hinv29 s29
  store_step with ih.eo__24eo_5ftypeof s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v36, s31, hinv31, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping hinv30 s30
  store_step with ih.eo__24bv_5fbitwidth s31 v36 _ hinv31 h64 (hG.rem hrem) h_v36 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v36 hinv31 s31 v36
  step as ⟨e_v38, he_v38⟩
  store_step with Store.builtin_spec_is_z s32 e_v38 (by rw [he_v38]; rfl) h_v37 hinv32 h64 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v37 he_v38 hinv32 e_v38 s32 v37
  have h_ite_v70 := (show if_36_eo__24bv_5fmk_5fbitblast_5fstep s33 v38 v5 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_36_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s33
    rcases Store.boolean_value_term h_v38 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
    · ite_branch hbv_39
      store_step with ih.eo__24eo_5ftypeof s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 v38
      store_step with ih.eo__24bv_5fbitwidth s34 v39 _ hinv34 h64 (hG.rem hrem) h_v39 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v39 v39
      step as ⟨e_v41, he_v41⟩
      store_step with Store.builtin_spec_is_neg s35 e_v41 (by rw [he_v41]; rfl) h_v40 hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v40 he_v41 e_v41 v40
      have h_ite_v65 := (show if_35_eo__24bv_5fmk_5fbitblast_5fstep s36 v41 v5 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_35_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v41 with ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩
        · ite_branch hbv_42
          store_step with Store.literal_boolean_spec s36 false hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          ite_done hinv37 hG with (eo_ite_true_rep _ hx_42 h_v42)
        · ite_branch hbv_42
          store_step with ih.eo__24eo_5ftypeof s36 v5 _ hinv36 h64 (hG.rem hrem) h_v5 as ⟨v43, s37, hinv37, h_v43⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v41 v41
          store_step with ih.eo__24bv_5fbitwidth s37 v43 _ hinv37 h64 (hG.rem hrem) h_v43 as ⟨v44, s38, hinv38, h_v44⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v43 v43
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s38 2#u32 (2) (by scalar_tac) hinv38 h64 as ⟨v45, s39, hinv39, h_v45⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping
          store_step with ih.eo__24eo_5ftypeof s39 v5 _ hinv39 h64 (hG.rem hrem) h_v5 as ⟨v46, s40, hinv40, h_v46⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping
          store_step with ih.eo__24bv_5fbitwidth s40 v46 _ hinv40 h64 (hG.rem hrem) h_v46 as ⟨v47, s41, hinv41, h_v47⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v46 v46
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_is_z s41 e_v48 (by rw [he_v48]; rfl) h_v47 hinv41 h64 as ⟨v48, s42, hinv42, h_v48⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v47 he_v48 e_v48 v47
          have h_ite_v62 := (show if_34_eo__24bv_5fmk_5fbitblast_5fstep s42 v48 v5 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_34_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v48 with ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩ | ⟨hx_49, hbv_49⟩
            · ite_branch hbv_49
              store_step with ih.eo__24eo_5ftypeof s42 v5 _ hinv42 h64 (hG.rem hrem) h_v5 as ⟨v49, s43, hinv43, h_v49⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 v48
              store_step with ih.eo__24bv_5fbitwidth s43 v49 _ hinv43 h64 (hG.rem hrem) h_v49 as ⟨v50, s44, hinv44, h_v50⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v49 v49
              step as ⟨e_v51, he_v51⟩
              store_step with Store.builtin_spec_is_neg s44 e_v51 (by rw [he_v51]; rfl) h_v50 hinv44 h64 as ⟨v51, s45, hinv45, h_v51⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v50 he_v51 e_v51 v50
              have h_ite_v57 := (show if_33_eo__24bv_5fmk_5fbitblast_5fstep s45 v51 v5 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_33_eo__24bv_5fmk_5fbitblast_5fstep
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s45
                rcases Store.boolean_value_term h_v51 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v52, s46, hinv46, h_v52⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  ite_done hinv46 hG with (eo_ite_true_rep _ hx_52 h_v52)
                · ite_branch hbv_52
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s45 2#u32 (2) (by scalar_tac) hinv45 h64 as ⟨v53, s46, hinv46, h_v53⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v51 v51
                  store_step with ih.eo__24eo_5ftypeof s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v54, s47, hinv47, h_v54⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping
                  store_step with ih.eo__24bv_5fbitwidth s47 v54 _ hinv47 h64 (hG.rem hrem) h_v54 as ⟨v55, s48, hinv48, h_v55⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v53 dropping h_v54 hinv47 s47 v54
                  step as ⟨e_v56, he_v56⟩
                  store_step with Store.builtin_spec_log s48 e_v56 (by rw [he_v56]; rfl) h_v53 h_v55 hinv48 h64 as ⟨v56, s49, hinv49, h_v56⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v53 h_v55 he_v56 hinv48 e_v56 s48 v53 v55
                  ite_done hinv49 hG with (eo_ite_false_rep _ hx_52 h_v56)
                · ite_branch hbv_52
                  ite_stuck hinv45 hG with hx_52)
              store_step with h_ite_v57 as ⟨v57, s46, hinv46, h_v57⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v57 h_v51 v51
              ite_done hinv46 hG with (eo_ite_true_rep _ hx_49 h_v57)
            · ite_branch hbv_49
              step as ⟨e_v58, he_v58⟩
              store_step with CtorSpec.eo_int_2elog2.construct s42 e_v58 (by rw [he_v58]; exact empty_args) hinv42 h64 as ⟨v58, s43, hinv43, h_v58⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v48 he_v58 e_v58 v48
              store_step with ih.eo__24eo_5ftypeof s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v59, s44, hinv44, h_v59⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping
              store_step with ih.eo__24bv_5fbitwidth s44 v59 _ hinv44 h64 (hG.rem hrem) h_v59 as ⟨v60, s45, hinv45, h_v60⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 h_v58 dropping h_v59 v59
              store_step with Store.apply_mk_rep s45 v58 v60 _ _ hinv45 h64 h_v58 h_v60 as ⟨v61, s46, hinv46, h_v61⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_v58 h_v60 v58 v60
              ite_done hinv46 hG with (eo_ite_false_rep _ hx_49 h_v61)
            · ite_branch hbv_49
              ite_stuck hinv42 hG with hx_49)
          store_step with h_ite_v62 as ⟨v62, s43, hinv43, h_v62⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 h_v45 dropping h_ite_v62 h_v48 v48
          step as ⟨e_v63, he_v63⟩
          store_step with Store.builtin_spec_pow s43 e_v63 (by rw [he_v63]; rfl) h_v45 h_v62 hinv43 h64 as ⟨v63, s44, hinv44, h_v63⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v44 dropping h_v45 h_v62 he_v63 e_v63 v45 v62
          step as ⟨e_v64, he_v64⟩
          store_step with Store.builtin_spec_eq s44 e_v64 (by rw [he_v64]; rfl) h_v44 h_v63 hinv44 h64 as ⟨v64, s45, hinv45, h_v64⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v44 h_v63 he_v64 e_v64 v44 v63
          ite_done hinv45 hG with (eo_ite_false_rep _ hx_42 h_v64)
        · ite_branch hbv_42
          ite_stuck hinv36 hG with hx_42)
      store_step with h_ite_v65 as ⟨v65, s37, hinv37, h_v65⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v65 h_v41 v41
      ite_done hinv37 hG with (eo_ite_true_rep _ hx_39 h_v65)
    · ite_branch hbv_39
      step as ⟨e_v66, he_v66⟩
      store_step with CtorSpec.eo_int_2eispow2.construct s33 e_v66 (by rw [he_v66]; exact empty_args) hinv33 h64 as ⟨v66, s34, hinv34, h_v66⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v38 he_v66 e_v66 v38
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v67, s35, hinv35, h_v67⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping
      store_step with ih.eo__24bv_5fbitwidth s35 v67 _ hinv35 h64 (hG.rem hrem) h_v67 as ⟨v68, s36, hinv36, h_v68⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v66 dropping h_v67 v67
      store_step with Store.apply_mk_rep s36 v66 v68 _ _ hinv36 h64 h_v66 h_v68 as ⟨v69, s37, hinv37, h_v69⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v66 h_v68 v66 v68
      ite_done hinv37 hG with (eo_ite_false_rep _ hx_39 h_v69)
    · ite_branch hbv_39
      ite_stuck hinv33 hG with hx_39)
  store_step with h_ite_v70 as ⟨v70, s34, hinv34, h_v70⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v70 h_v38 hinv33 s33 v38
  have h_ite_v107 := (show if_41_eo__24bv_5fmk_5fbitblast_5fstep s34 v70 v5 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_41_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s34
    rcases Store.boolean_value_term h_v70 with ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩ | ⟨hx_71, hbv_71⟩
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v71, s35, hinv35, h_v71⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v71 _ hinv35 h64 (hG.rem hrem) h_v71 as ⟨v72, s36, hinv36, h_v72⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v71 v71
      step as ⟨e_v73, he_v73⟩
      store_step with Store.builtin_spec_is_z s36 e_v73 (by rw [he_v73]; rfl) h_v72 hinv36 h64 as ⟨v73, s37, hinv37, h_v73⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v72 he_v73 e_v73 v72
      have h_ite_v87 := (show if_38_eo__24bv_5fmk_5fbitblast_5fstep s37 v73 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_38_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v73 with ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩ | ⟨hx_74, hbv_74⟩
        · ite_branch hbv_74
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v74, s38, hinv38, h_v74⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 v73
          store_step with ih.eo__24bv_5fbitwidth s38 v74 _ hinv38 h64 (hG.rem hrem) h_v74 as ⟨v75, s39, hinv39, h_v75⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v74 v74
          step as ⟨e_v76, he_v76⟩
          store_step with Store.builtin_spec_is_neg s39 e_v76 (by rw [he_v76]; rfl) h_v75 hinv39 h64 as ⟨v76, s40, hinv40, h_v76⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v75 he_v76 e_v76 v75
          have h_ite_v82 := (show if_37_eo__24bv_5fmk_5fbitblast_5fstep s40 v76 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_37_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v76 with ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v77, s41, hinv41, h_v77⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_77 h_v77)
            · ite_branch hbv_77
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v78, s41, hinv41, h_v78⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v76 v76
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v79, s42, hinv42, h_v79⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v79 _ hinv42 h64 (hG.rem hrem) h_v79 as ⟨v80, s43, hinv43, h_v80⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v78 dropping h_v79 v79
              step as ⟨e_v81, he_v81⟩
              store_step with Store.builtin_spec_log s43 e_v81 (by rw [he_v81]; rfl) h_v78 h_v80 hinv43 h64 as ⟨v81, s44, hinv44, h_v81⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v78 h_v80 he_v81 e_v81 v78 v80
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_77 h_v81)
            · ite_branch hbv_77
              ite_stuck hinv40 hG with hx_77)
          store_step with h_ite_v82 as ⟨v82, s41, hinv41, h_v82⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v82 h_v76 v76
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_74 h_v82)
        · ite_branch hbv_74
          step as ⟨e_v83, he_v83⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v83 (by rw [he_v83]; exact empty_args) hinv37 h64 as ⟨v83, s38, hinv38, h_v83⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v73 he_v83 e_v83 v73
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v84, s39, hinv39, h_v84⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v84 _ hinv39 h64 (hG.rem hrem) h_v84 as ⟨v85, s40, hinv40, h_v85⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v83 dropping h_v84 v84
          store_step with Store.apply_mk_rep s40 v83 v85 _ _ hinv40 h64 h_v83 h_v85 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v83 h_v85 v83 v85
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_74 h_v86)
        · ite_branch hbv_74
          ite_stuck hinv37 hG with hx_74)
      store_step with h_ite_v87 as ⟨v87, s38, hinv38, h_v87⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v87 h_v73 v73
      ite_done hinv38 hG with (eo_ite_true_rep _ hx_71 h_v87)
    · ite_branch hbv_71
      store_step with ih.eo__24eo_5ftypeof s34 v5 _ hinv34 h64 (hG.rem hrem) h_v5 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v70 v70
      store_step with ih.eo__24bv_5fbitwidth s35 v88 _ hinv35 h64 (hG.rem hrem) h_v88 as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v88 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s36 e_v90 (by rw [he_v90]; rfl) h_v89 hinv36 h64 as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v104 := (show if_40_eo__24bv_5fmk_5fbitblast_5fstep s37 v90 v5 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_40_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s37
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24eo_5ftypeof s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 v90
          store_step with ih.eo__24bv_5fbitwidth s38 v91 _ hinv38 h64 (hG.rem hrem) h_v91 as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v91 v91
          step as ⟨e_v93, he_v93⟩
          store_step with Store.builtin_spec_is_neg s39 e_v93 (by rw [he_v93]; rfl) h_v92 hinv39 h64 as ⟨v93, s40, hinv40, h_v93⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v92 he_v93 e_v93 v92
          have h_ite_v99 := (show if_39_eo__24bv_5fmk_5fbitblast_5fstep s40 v93 v5 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_39_eo__24bv_5fmk_5fbitblast_5fstep
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s40
            rcases Store.boolean_value_term h_v93 with ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩ | ⟨hx_94, hbv_94⟩
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v94, s41, hinv41, h_v94⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              ite_done hinv41 hG with (eo_ite_true_rep _ hx_94 h_v94)
            · ite_branch hbv_94
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s40 2#u32 (2) (by scalar_tac) hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v93 v93
              store_step with ih.eo__24eo_5ftypeof s41 v5 _ hinv41 h64 (hG.rem hrem) h_v5 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping
              store_step with ih.eo__24bv_5fbitwidth s42 v96 _ hinv42 h64 (hG.rem hrem) h_v96 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v95 dropping h_v96 v96
              step as ⟨e_v98, he_v98⟩
              store_step with Store.builtin_spec_log s43 e_v98 (by rw [he_v98]; rfl) h_v95 h_v97 hinv43 h64 as ⟨v98, s44, hinv44, h_v98⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v95 h_v97 he_v98 hinv43 e_v98 s43 v95 v97
              ite_done hinv44 hG with (eo_ite_false_rep _ hx_94 h_v98)
            · ite_branch hbv_94
              ite_stuck hinv40 hG with hx_94)
          store_step with h_ite_v99 as ⟨v99, s41, hinv41, h_v99⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v99 h_v93 v93
          ite_done hinv41 hG with (eo_ite_true_rep _ hx_91 h_v99)
        · ite_branch hbv_91
          step as ⟨e_v100, he_v100⟩
          store_step with CtorSpec.eo_int_2elog2.construct s37 e_v100 (by rw [he_v100]; exact empty_args) hinv37 h64 as ⟨v100, s38, hinv38, h_v100⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v90 he_v100 e_v100 v90
          store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v101, s39, hinv39, h_v101⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping
          store_step with ih.eo__24bv_5fbitwidth s39 v101 _ hinv39 h64 (hG.rem hrem) h_v101 as ⟨v102, s40, hinv40, h_v102⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v100 dropping h_v101 v101
          store_step with Store.apply_mk_rep s40 v100 v102 _ _ hinv40 h64 h_v100 h_v102 as ⟨v103, s41, hinv41, h_v103⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v100 h_v102 v100 v102
          ite_done hinv41 hG with (eo_ite_false_rep _ hx_91 h_v103)
        · ite_branch hbv_91
          ite_stuck hinv37 hG with hx_91)
      store_step with h_ite_v104 as ⟨v104, s38, hinv38, h_v104⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v104 h_v90 v90
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s38 1#u32 (1) (by scalar_tac) hinv38 h64 as ⟨v105, s39, hinv39, h_v105⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 h_v104 dropping
      step as ⟨e_v106, he_v106⟩
      store_step with Store.builtin_spec_add s39 e_v106 (by rw [he_v106]; rfl) h_v104 h_v105 hinv39 h64 as ⟨v106, s40, hinv40, h_v106⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_v104 h_v105 he_v106 e_v106 v104 v105
      ite_done hinv40 hG with (eo_ite_false_rep _ hx_71 h_v106)
    · ite_branch hbv_71
      ite_stuck hinv34 hG with hx_71)
  store_step with h_ite_v107 as ⟨v107, s35, hinv35, h_v107⟩ growing hG carrying h_v2 h_v5 h_v34 h_v35 dropping h_ite_v107 h_v70 hinv34 s34 v70
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s35 v5 v2 v35 v107 _ _ _ _ hinv35 h64 (hG.rem hrem) h_v5 h_v2 h_v35 h_v107 as ⟨v108, s36, hinv36, h_v108⟩ growing hG carrying h_v5 h_v34 dropping h_v107 h_v2 h_v35 hinv35 s35 v107 v2 v35
  step as ⟨e_v109, he_v109⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s36 e_v109 (by rw [he_v109]; exact empty_args) hinv36 h64 as ⟨v109, s37, hinv37, h_v109⟩ growing hG carrying h_v5 h_v34 h_v108 dropping he_v109 hinv36 e_v109 s36
  store_step with Store.literal_boolean_spec s37 false hinv37 h64 as ⟨v110, s38, hinv38, h_v110⟩ growing hG carrying h_v5 h_v34 h_v108 h_v109 dropping hinv37 s37
  store_step with ih.eo__24eo_5ftypeof s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v111, s39, hinv39, h_v111⟩ growing hG carrying h_v34 h_v108 h_v109 h_v110 dropping h_v5 hinv38 s38 v5
  store_step with ih.eo__24bv_5fbitwidth s39 v111 _ hinv39 h64 (hG.rem hrem) h_v111 as ⟨v112, s40, hinv40, h_v112⟩ growing hG carrying h_v34 h_v108 h_v109 h_v110 dropping h_v111 hinv39 s39 v111
  step as ⟨e_v113, he_v113⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v113 (by rw [he_v113]; rfl) h_v109 h_v110 h_v112 hinv40 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v113, s41, hinv41, h_v113⟩ growing hG carrying h_v34 h_v108 dropping h_v109 h_v110 h_v112 he_v113 hinv40 e_v113 s40 v109 v110 v112
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fite s41 v34 v108 v113 _ _ _ hinv41 h64 (hG.rem hrem) h_v34 h_v108 h_v113 as ⟨v114, s42, hinv42, h_v114⟩ growing hG carrying dropping h_v108 h_v113 h_v34 hinv41 s41 v108 v113 v34
  case_done hinv42 hG with h_v114 in EoCases.__bv_mk_bitblast_step.case_21 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_22_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_22_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_22 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_22 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_22_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_22
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_22
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvcomp.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_22
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_and.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s3 v5 v2 _ _ hinv3 h64 (hG.rem hrem) h_v5 h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_v2 h_v5 hinv3 s3 v2 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v7 dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  store_step with Store.apply_mk_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v7 hinv5 s5 v10 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s6 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v11 dropping hinv6 s6
  store_step with Store.apply_mk_rep s7 v11 v12 _ _ hinv7 h64 h_v11 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v11 h_v12 hinv7 s7 v11 v12
  case_done hinv8 hG with h_v13 in EoCases.__bv_mk_bitblast_step.case_22 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_23_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_23_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_23 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_23_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_23
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_23
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvultbv.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_23
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24bv_5fbitblast_5fult s3 v5 v2 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v5 h_v2 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  store_step with Store.apply_mk_rep s4 v7 v9 _ _ hinv4 h64 h_v7 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 hinv4 s4 v7 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s5 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v10 dropping hinv5 s5
  store_step with Store.apply_mk_rep s6 v10 v11 _ _ hinv6 h64 h_v10 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v10 h_v11 hinv6 s6 v10 v11
  case_done hinv7 hG with h_v12 in EoCases.__bv_mk_bitblast_step.case_23 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_24_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_24_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_24 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_24 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_24_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_24
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_24
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvsltbv.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step.case_24
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_v8 h_v5 hinv3 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v7 dropping h_v5 h_v8 he_v9 hinv3 e_v9 s3 v5 v8
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s4 e_v10 (by rw [he_v10]; exact empty_args) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v7 h_v9 dropping he_v10 hinv4 e_v10 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s5 e_v11 (by rw [he_v11]; rfl) h_v10 h_v2 hinv5 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v7 h_v9 dropping h_v10 h_v2 he_v11 hinv5 e_v11 s5 v10 v2
  store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v7 h_v9 h_v11 dropping hinv6 s6
  store_step with ih.eo__24bv_5fbitblast_5fslt_5fimpl s7 v9 v11 v12 _ _ _ hinv7 h64 (hG.rem hrem) h_v9 h_v11 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v7 dropping h_v11 h_v12 h_v9 hinv7 s7 v11 v12 v9
  store_step with Store.apply_mk_rep s8 v7 v13 _ _ hinv8 h64 h_v7 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v7 hinv8 s8 v13 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s9 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v14 dropping hinv9 s9
  store_step with Store.apply_mk_rep s10 v14 v15 _ _ hinv10 h64 h_v14 h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v14 h_v15 hinv10 s10 v14 v15
  case_done hinv11 hG with h_v16 in EoCases.__bv_mk_bitblast_step.case_24 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_25_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_25_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_25 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_25 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_25_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step.case_25
  pat_destruct CtorSpec.eo_sign_5fextend.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__bv_mk_bitblast_step.case_25
  obtain hn_v4 := CtorSpec.eo_sign_5fextend.fields_ne_stuck hinv h_v1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 he_v5 e_v5 v1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v6 (by rw [he_v6]; exact empty_args) hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping he_v6 hinv1 e_v6 s1
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s2 e_v7 (by rw [he_v7]; rfl) h_v6 h_v2 hinv2 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 he_v7 hinv2 e_v7 s2 v6
  store_step with ih.eo__24bv_5fbitblast_5fhead s3 v7 _ hinv3 h64 (hG.rem hrem) h_v7 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v7 hinv3 s3 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s4 e_v9 (by rw [he_v9]; rfl) h_v5 h_v8 h_v4 hinv4 h64 (hG.rem hrem) op_not_left_eo__40from_5fbools as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v8 he_v9 hinv4 e_v9 s4 v4 v5 v8
  store_step with ih.eo__24bv_5fbitblast_5fconcat s5 v2 v9 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v9 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying dropping h_v2 h_v9 hinv5 s5 v2 v9
  case_done hinv6 hG with h_v10 in EoCases.__bv_mk_bitblast_step.case_25 using hn_a0 hn_v1 hn_v2 hn_v4

theorem case_26_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_26_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step.case_26 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_26_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_is_bin s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  have h_ite_v25 := (show if_47_eo__24bv_5fmk_5fbitblast_5fstep s1 v0 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_47_eo__24bv_5fmk_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      step as ⟨e_v1, he_v1⟩
      store_step with Store.builtin_spec_len s1 e_v1 (by rw [he_v1]; rfl) h_a0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 he_v1 e_v1 v0
      step as ⟨e_v2, he_v2⟩
      store_step with Store.builtin_spec_is_neg s2 e_v2 (by rw [he_v2]; rfl) h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 dropping h_v1 he_v2 e_v2 v1
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v2 dropping
      have h_req_v10 := (show requires_45_eo__24bv_5fmk_5fbitblast_5fstep s4 v2 v3 a0 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_45_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        req_same v2 v3 with h_v2 h_v3 using hinv4 hG
        req_stuck h_v2 as hq_v2 using hinv4 hG
        step as ⟨e_v4, he_v4⟩
        store_step with CtorSpec.eo__40_40TypedList_2econs.construct s4 e_v4 (by rw [he_v4]; exact empty_args) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 dropping h_v2 h_v3 he_v4 e_v4 v2 v3
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by scalar_tac) hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v4 dropping
        step as ⟨e_v6, he_v6⟩
        store_step with Store.builtin_spec_len s6 e_v6 (by rw [he_v6]; rfl) h_a0 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 h_v5 dropping he_v6 e_v6
        step as ⟨e_v7, he_v7⟩
        store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v7 (by rw [he_v7]; rfl) h_v4 h_v5 h_v6 hinv7 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 dropping h_v4 h_v5 h_v6 he_v7 e_v7 v4 v5 v6
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by scalar_tac) hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v7 dropping
        store_step with ih.eo__24iota_5frec s9 v7 v8 _ _ hinv9 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 dropping h_v7 h_v8 v7 v8
        req_done hinv10 hG with h_v9 using hq_v2)
      store_step with h_req_v10 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 dropping h_req_v10 h_v2 h_v3 v2 v3
      store_step with ih.eo__24bv_5fconst_5fto_5fbitlist_5frec s11 a0 v10 _ _ hinv11 h64 (hG.rem hrem) h_a0 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 dropping h_v10 v10
      ite_done hinv12 hG with (eo_ite_true_rep _ hx_1 h_v11)
    · ite_branch hbv_1
      store_step with ih.eo__24eo_5ftypeof s1 a0 _ hinv1 h64 (hG.rem hrem) h_a0 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 dropping h_v0 v0
      store_step with ih.eo__24bv_5fbitwidth s2 v12 _ hinv2 h64 (hG.rem hrem) h_v12 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 dropping h_v12 v12
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_is_neg s3 e_v14 (by rw [he_v14]; rfl) h_v13 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 dropping h_v13 he_v14 hinv3 e_v14 s3 v13
      store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_v14 dropping hinv4 s4
      have h_req_v23 := (show requires_46_eo__24bv_5fmk_5fbitblast_5fstep s5 v14 v15 a0 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_46_eo__24bv_5fmk_5fbitblast_5fstep
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        req_same v14 v15 with h_v14 h_v15 using hinv5 hG
        req_stuck h_v14 as hq_v14 using hinv5 hG
        step as ⟨e_v16, he_v16⟩
        store_step with CtorSpec.eo__40_40TypedList_2econs.construct s5 e_v16 (by rw [he_v16]; exact empty_args) hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 dropping h_v14 h_v15 he_v16 hinv5 e_v16 s5 v14 v15
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by scalar_tac) hinv6 h64 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_v16 dropping hinv6 s6
        store_step with ih.eo__24eo_5ftypeof s7 a0 _ hinv7 h64 (hG.rem hrem) h_a0 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_v16 h_v17 dropping hinv7 s7
        store_step with ih.eo__24bv_5fbitwidth s8 v18 _ hinv8 h64 (hG.rem hrem) h_v18 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_v16 h_v17 dropping h_v18 hinv8 s8 v18
        step as ⟨e_v20, he_v20⟩
        store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v20 (by rw [he_v20]; rfl) h_v16 h_v17 h_v19 hinv9 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 dropping h_v16 h_v17 h_v19 he_v20 hinv9 e_v20 s9 v16 v17 v19
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_v20 dropping hinv10 s10
        store_step with ih.eo__24iota_5frec s11 v20 v21 _ _ hinv11 h64 (hG.rem hrem) h_v20 h_v21 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 dropping h_v20 h_v21 hinv11 s11 v20 v21
        req_done hinv12 hG with h_v22 using hq_v14)
      store_step with h_req_v23 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 dropping h_req_v23 h_v14 h_v15 hinv5 s5 v14 v15
      store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec s13 a0 v23 _ _ hinv13 h64 (hG.rem hrem) h_a0 h_v23 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying dropping h_a0 h_v23 hinv13 s13 v23
      ite_done hinv14 hG with (eo_ite_false_rep _ hx_1 h_v24)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v25 as ⟨v25, s2, hinv2, h_v25⟩ growing hG carrying dropping h_a0 h_ite_v25 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v25 in EoCases.__bv_mk_bitblast_step.case_26 using hn_a0

theorem cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_0 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_1 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_2 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_0 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_1 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_2 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_4 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_5 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_6 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_4 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_step with case_5_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] = [EoCases.__bv_mk_bitblast_step.case_4 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_5 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_4
  group_step with case_6_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] = [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_6 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_4 hl_5
  group_step with case_7_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] = [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_4 hl_5 hl_6
  group_none hinv4 hG with ⟨hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_8 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_9 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_10 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_8 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with case_9_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] = [EoCases.__bv_mk_bitblast_step.case_8 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_9 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with case_10_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] = [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_10 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_11 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with case_11_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] = [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_11 x_a0] ++ [] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_none hinv4 hG with ⟨hl_8, hl_9, hl_10, hl_11⟩

theorem cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_12 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_13 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_14 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_12_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_12 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0
  group_step with case_13_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_12 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_13 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hl_12
  group_step with case_14_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_14 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hl_12 hl_13
  group_step with case_15_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hl_12 hl_13 hl_14
  group_none hinv4 hG with ⟨hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_4_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_4_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_16 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_17 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_18 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_16_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_16 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] from rfl)
    otherwise ⟨hl_16⟩ using hn_a0
  group_step with case_17_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] = [EoCases.__bv_mk_bitblast_step.case_16 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_17 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] from rfl)
    otherwise ⟨hl_17⟩ using hn_a0 hl_16
  group_step with case_18_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] = [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_18 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_19 x_a0] from rfl)
    otherwise ⟨hl_18⟩ using hn_a0 hl_16 hl_17
  group_step with case_19_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] = [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_19 x_a0] ++ [] from rfl)
    otherwise ⟨hl_19⟩ using hn_a0 hl_16 hl_17 hl_18
  group_none hinv4 hG with ⟨hl_16, hl_17, hl_18, hl_19⟩

theorem cases_0_5_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_5_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_20 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_21 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_22 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_20_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_20 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] from rfl)
    otherwise ⟨hl_20⟩ using hn_a0
  group_step with case_21_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] = [EoCases.__bv_mk_bitblast_step.case_20 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_21 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] from rfl)
    otherwise ⟨hl_21⟩ using hn_a0 hl_20
  group_step with case_22_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] = [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_22 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_23 x_a0] from rfl)
    otherwise ⟨hl_22⟩ using hn_a0 hl_20 hl_21
  group_step with case_23_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] = [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_23 x_a0] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hn_a0 hl_20 hl_21 hl_22
  group_none hinv4 hG with ⟨hl_20, hl_21, hl_22, hl_23⟩

theorem cases_0_6_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_6_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_24 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_25 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with case_24_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_24 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] from rfl)
    otherwise ⟨hl_24⟩ using hn_a0
  group_step with case_25_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [EoCases.__bv_mk_bitblast_step.case_24 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_25 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_26 x_a0] from rfl)
    otherwise ⟨hl_25⟩ using hn_a0 hl_24
  group_step with case_26_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_26 x_a0] ++ [] from rfl)
    otherwise ⟨hl_26⟩ using hn_a0 hl_24 hl_25
  group_none hinv3 hG with ⟨hl_24, hl_25, hl_26⟩

theorem cases_1_0_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_1_0_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_0 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_1 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_2 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_3 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_4 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_5 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_6 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_7 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_8 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_9 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_10 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_11 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_12 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_13 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_14 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_0_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  group_step with cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  group_step with cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_12, hl_13, hl_14, hl_15⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_1_1_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_1_1_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step.case_16 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_17 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_18 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_19 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_20 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_21 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_22 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_23 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_24 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_25 x_a0 = none ∧ EoCases.__bv_mk_bitblast_step.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_1_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  group_step with cases_0_4_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19⟩ using hn_a0
  group_step with cases_0_5_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] from rfl)
    otherwise ⟨hl_20, hl_21, hl_22, hl_23⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19
  group_step with cases_0_6_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] ++ [] from rfl)
    otherwise ⟨hl_24, hl_25, hl_26⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23
  group_none hinv3 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26⟩

/-- logos's `__bv_mk_bitblast_step` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __bv_mk_bitblast_step x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0, EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step
  unfold EoCases.__bv_mk_bitblast_step.case_0 EoCases.__bv_mk_bitblast_step.case_1 EoCases.__bv_mk_bitblast_step.case_2 EoCases.__bv_mk_bitblast_step.case_3 EoCases.__bv_mk_bitblast_step.case_4 EoCases.__bv_mk_bitblast_step.case_5 EoCases.__bv_mk_bitblast_step.case_6 EoCases.__bv_mk_bitblast_step.case_7 EoCases.__bv_mk_bitblast_step.case_8 EoCases.__bv_mk_bitblast_step.case_9 EoCases.__bv_mk_bitblast_step.case_10 EoCases.__bv_mk_bitblast_step.case_11 EoCases.__bv_mk_bitblast_step.case_12 EoCases.__bv_mk_bitblast_step.case_13 EoCases.__bv_mk_bitblast_step.case_14 EoCases.__bv_mk_bitblast_step.case_15 EoCases.__bv_mk_bitblast_step.case_16 EoCases.__bv_mk_bitblast_step.case_17 EoCases.__bv_mk_bitblast_step.case_18 EoCases.__bv_mk_bitblast_step.case_19 EoCases.__bv_mk_bitblast_step.case_20 EoCases.__bv_mk_bitblast_step.case_21 EoCases.__bv_mk_bitblast_step.case_22 EoCases.__bv_mk_bitblast_step.case_23 EoCases.__bv_mk_bitblast_step.case_24 EoCases.__bv_mk_bitblast_step.case_25 EoCases.__bv_mk_bitblast_step.case_26
  logos_eq

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24bv_5fmk_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_1_0_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0, EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [] ++ [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hn_a0
  body_group_step with cases_1_1_eo__24bv_5fmk_5fbitblast_5fstep_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0, EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] = [EoCases.__bv_mk_bitblast_step.case_0 x_a0, EoCases.__bv_mk_bitblast_step.case_1 x_a0, EoCases.__bv_mk_bitblast_step.case_2 x_a0, EoCases.__bv_mk_bitblast_step.case_3 x_a0, EoCases.__bv_mk_bitblast_step.case_4 x_a0, EoCases.__bv_mk_bitblast_step.case_5 x_a0, EoCases.__bv_mk_bitblast_step.case_6 x_a0, EoCases.__bv_mk_bitblast_step.case_7 x_a0, EoCases.__bv_mk_bitblast_step.case_8 x_a0, EoCases.__bv_mk_bitblast_step.case_9 x_a0, EoCases.__bv_mk_bitblast_step.case_10 x_a0, EoCases.__bv_mk_bitblast_step.case_11 x_a0, EoCases.__bv_mk_bitblast_step.case_12 x_a0, EoCases.__bv_mk_bitblast_step.case_13 x_a0, EoCases.__bv_mk_bitblast_step.case_14 x_a0, EoCases.__bv_mk_bitblast_step.case_15 x_a0] ++ [EoCases.__bv_mk_bitblast_step.case_16 x_a0, EoCases.__bv_mk_bitblast_step.case_17 x_a0, EoCases.__bv_mk_bitblast_step.case_18 x_a0, EoCases.__bv_mk_bitblast_step.case_19 x_a0, EoCases.__bv_mk_bitblast_step.case_20 x_a0, EoCases.__bv_mk_bitblast_step.case_21 x_a0, EoCases.__bv_mk_bitblast_step.case_22 x_a0, EoCases.__bv_mk_bitblast_step.case_23 x_a0, EoCases.__bv_mk_bitblast_step.case_24 x_a0, EoCases.__bv_mk_bitblast_step.case_25 x_a0, EoCases.__bv_mk_bitblast_step.case_26 x_a0] ++ [] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 in EoCases.__bv_mk_bitblast_step.case_0 EoCases.__bv_mk_bitblast_step.case_1 EoCases.__bv_mk_bitblast_step.case_2 EoCases.__bv_mk_bitblast_step.case_3 EoCases.__bv_mk_bitblast_step.case_4 EoCases.__bv_mk_bitblast_step.case_5 EoCases.__bv_mk_bitblast_step.case_6 EoCases.__bv_mk_bitblast_step.case_7 EoCases.__bv_mk_bitblast_step.case_8 EoCases.__bv_mk_bitblast_step.case_9 EoCases.__bv_mk_bitblast_step.case_10 EoCases.__bv_mk_bitblast_step.case_11 EoCases.__bv_mk_bitblast_step.case_12 EoCases.__bv_mk_bitblast_step.case_13 EoCases.__bv_mk_bitblast_step.case_14 EoCases.__bv_mk_bitblast_step.case_15 EoCases.__bv_mk_bitblast_step.case_16 EoCases.__bv_mk_bitblast_step.case_17 EoCases.__bv_mk_bitblast_step.case_18 EoCases.__bv_mk_bitblast_step.case_19 EoCases.__bv_mk_bitblast_step.case_20 EoCases.__bv_mk_bitblast_step.case_21 EoCases.__bv_mk_bitblast_step.case_22 EoCases.__bv_mk_bitblast_step.case_23 EoCases.__bv_mk_bitblast_step.case_24 EoCases.__bv_mk_bitblast_step.case_25 EoCases.__bv_mk_bitblast_step.case_26

theorem eo__24bv_5fmk_5fbitblast_5fstep_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24bv_5fmk_5fbitblast_5fstep
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep s1 a0) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_add.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__bv_mk_bitblast_step_add.case_0 x_a0 x_a1 = some (__bv_mk_bitblast_step_add y0 y1)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_add.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_add.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_add.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvadd.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_add.case_0
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s2 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24bv_5fripple_5fcarry_5fadder_5f2 s3 a1 v5 v7 v8 _ _ _ _ hinv3 h64 (hG.rem hrem) h_a1 h_v5 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a1 h_v5 h_v7 h_v8 hinv3 s3 v5 v7 v8
  store_step with ih.eo__24pair_5fsecond s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 hinv4 s4 v9
  case_again hinv5 hG with h_v2 h_v10 in EoCases.__bv_mk_bitblast_step_add.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_add.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__bv_mk_bitblast_step_add.case_1 x_a0 x_a1 = some (__bv_mk_bitblast_step_add y0 y1)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_add.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_to_z s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0 he_v0 e_v0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by scalar_tac) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_v0 dropping hinv1 s1
  have h_req_v2 := (show requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s2 v0 v1 a1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v0 v1 with h_v0 h_v1 using hinv2 hG
    req_stuck h_v0 as hq_v0 using hinv2 hG
    req_done hinv2 hG with h_a1 using hq_v0)
  store_step with h_req_v2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_req_v2 h_v0 h_v1 hinv2 s2 v0 v1
  case_done hinv3 hG with h_v2 in EoCases.__bv_mk_bitblast_step_add.case_1 using hn_a0 hn_a1

/-- logos's `__bv_mk_bitblast_step_add` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fadd.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __bv_mk_bitblast_step_add x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_add.case_0 x_a0 x_a1, EoCases.__bv_mk_bitblast_step_add.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_add
  unfold EoCases.__bv_mk_bitblast_step_add.case_0 EoCases.__bv_mk_bitblast_step_add.case_1
  logos_eq

theorem step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__bv_mk_bitblast_step_add x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __bv_mk_bitblast_step_add x_a0 x_a1 = __bv_mk_bitblast_step_add y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fadd.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__bv_mk_bitblast_step_add.case_0 EoCases.__bv_mk_bitblast_step_add.case_1

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_add x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_add x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_loop
  step with step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fadd.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fadd
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 34#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd s1 a0 a1) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_add x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_34 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_34 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_bitwise.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__bv_mk_bitblast_step_bitwise.case_0 x_a0 x_a1 x_a2 x_a3 = some (__bv_mk_bitblast_step_bitwise y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_bitwise.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_bitwise.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_bitwise.case_0
  pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_bitwise.case_0
  store_step with ih.eo__24bv_5fbitblast_5fapply_5fbinary s a1 a3 v5 _ _ _ hinv h64 hrem h_a1 h_a3 h_v5 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_a2 h_a3 h_v1 h_v4 h_v5 v1 v4 v5
  case_again hinv1 hG with h_a0 h_a1 h_v2 h_v6 in EoCases.__bv_mk_bitblast_step_bitwise.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_bitwise.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__bv_mk_bitblast_step_bitwise.case_1 x_a0 x_a1 x_a2 x_a3 = some (__bv_mk_bitblast_step_bitwise y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_bitwise.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftypeof s a2 _ hinv h64 hrem h_a2 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a2 h_a3 dropping
  store_step with ih.eo__24eo_5fnil s1 a0 v0 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 h_a3 dropping h_a0 h_v0 hinv1 s1 v0
  have h_req_v2 := (show requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s2 a2 v1 a3 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same a2 v1 with h_a2 h_v1 using hinv2 hG
    req_stuck h_a2 as hq_a2 using hinv2 hG
    req_done hinv2 hG with h_a3 using hq_a2)
  store_step with h_req_v2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a2 h_req_v2 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__bv_mk_bitblast_step_bitwise.case_1 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's fall-through helpers of `__bv_mk_bitblast_step_bitwise`, each the program's cases from its first on. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3 =
      firstSome [EoCases.__bv_mk_bitblast_step_bitwise.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___bv_mk_bitblast_step_bitwise
  unfold EoCases.__bv_mk_bitblast_step_bitwise.case_1
  logos_eq_deep

/-- logos's `__bv_mk_bitblast_step_bitwise` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_bitwise.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__bv_mk_bitblast_step_bitwise.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_bitwise
  unfold EoCases.__bv_mk_bitblast_step_bitwise.case_0
  have hn := eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise.helper_1
  logos_eq_deep

theorem step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          __bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3 = __bv_mk_bitblast_step_bitwise y0 y1 y2 y3
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  round_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3
  round_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 in EoCases.__bv_mk_bitblast_step_bitwise.case_0 EoCases.__bv_mk_bitblast_step_bitwise.case_1

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 →
      body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 hk hinv hrem h_a0 h_a1 h_a2 h_a3
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_loop
  step with step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 35#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_bitwise x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_35 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_35 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_concat.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_concat.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_concat.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__bv_mk_bitblast_step_concat.case_0 using hn_a0

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_concat.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_concat.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_concat.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_concat.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_concat.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_concat.case_1
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  store_step with ih.eo__24bv_5fbitblast_5fconcat s2 v7 v5 _ _ hinv2 h64 (hG.rem hrem) h_v7 h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv2 s2 v5 v7
  case_done hinv3 hG with h_v8 in EoCases.__bv_mk_bitblast_step_concat.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__bv_mk_bitblast_step_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fconcat.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __bv_mk_bitblast_step_concat x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_concat.case_0 x_a0, EoCases.__bv_mk_bitblast_step_concat.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_concat
  unfold EoCases.__bv_mk_bitblast_step_concat.case_0 EoCases.__bv_mk_bitblast_step_concat.case_1
  logos_eq

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_concat x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fconcat.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__bv_mk_bitblast_step_concat.case_0 EoCases.__bv_mk_bitblast_step_concat.case_1

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fconcat.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fconcat
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 36#u32 _ [a0] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat s1 a0) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_concat x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_36 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_36 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_eq_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_eq_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__bv_mk_bitblast_step_eq_rec.case_0 using hn_a0 hn_a1

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_eq_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_eq_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 he_v13 hinv1 e_v13 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo_and.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__3d.construct s3 e_v15 (by rw [he_v15]; exact empty_args) hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v14 dropping he_v15 hinv3 e_v15 s3
  store_step with Store.apply_rep s4 v15 v5 _ _ hinv4 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping h_v15 h_v5 hinv4 s4 v15 v5
  store_step with Store.apply_rep s5 v16 v12 _ _ hinv5 h64 h_v16 h_v12 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v14 dropping h_v12 h_v16 hinv5 s5 v12 v16
  store_step with Store.apply_rep s6 v14 v17 _ _ hinv6 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v9 dropping h_v14 h_v17 hinv6 s6 v14 v17
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s7 v2 v9 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v9 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v18 dropping h_v2 h_v9 hinv7 s7 v2 v9
  store_step with Store.apply_mk_rep s8 v18 v19 _ _ hinv8 h64 h_v18 h_v19 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v18 h_v19 hinv8 s8 v18 v19
  case_done hinv9 hG with h_v20 in EoCases.__bv_mk_bitblast_step_eq_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- logos's `__bv_mk_bitblast_step_eq_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __bv_mk_bitblast_step_eq_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_eq_rec.case_0 x_a0 x_a1, EoCases.__bv_mk_bitblast_step_eq_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_eq_rec
  unfold EoCases.__bv_mk_bitblast_step_eq_rec.case_0 EoCases.__bv_mk_bitblast_step_eq_rec.case_1
  logos_eq

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_eq_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__bv_mk_bitblast_step_eq_rec.case_0 EoCases.__bv_mk_bitblast_step_eq_rec.case_1

theorem eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 37#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_eq_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_37 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_37 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_ite.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_ite.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  pat_unapply h_a1 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_v5 h_v10 h_v12 h_v13 dropping h_a1 h_v2 h_v7 h_v9 he_v14 hinv2 e_v14 s2 v2 v7 v9
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  pat_unapply h_a2 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv3 else hinv3 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv3 else hinv3 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s3 e_v21 (by rw [he_v21]; exact empty_args) hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v19 h_v20 dropping h_a2 h_v12 h_v14 h_v16 he_v21 hinv3 e_v21 s3 v12 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv4 else hinv4 hG in EoCases.__bv_mk_bitblast_step_ite.case_0
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s4 e_v22 (by rw [he_v22]; exact empty_args) hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 dropping h_v19 h_v21 he_v22 hinv4 e_v22 s4 v19 v21
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo_and.construct s5 e_v23 (by rw [he_v23]; exact empty_args) hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 dropping he_v23 hinv5 e_v23 s5
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo_or.construct s6 e_v24 (by rw [he_v24]; exact empty_args) hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 h_v23 dropping he_v24 hinv6 e_v24 s6
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo_not.construct s7 e_v25 (by rw [he_v25]; exact empty_args) hinv7 h64 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 h_v23 h_v24 dropping he_v25 hinv7 e_v25 s7
  store_step with Store.apply_rep s8 v25 v5 _ _ hinv8 h64 h_v25 h_v5 (by ns_tac) (by ns_tac) as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 h_v23 h_v24 dropping h_v25 hinv8 s8 v25
  store_step with Store.apply_rep s9 v24 v26 _ _ hinv9 h64 h_v24 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 h_v23 dropping h_v24 h_v26 hinv9 s9 v24 v26
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo_or.construct s10 e_v28 (by rw [he_v28]; exact empty_args) hinv10 h64 as ⟨v28, s11, hinv11, h_v28⟩ growing hG carrying h_v5 h_v10 h_v13 h_v17 h_v20 h_v22 h_v23 h_v27 dropping he_v28 hinv10 e_v28 s10
  store_step with Store.apply_rep s11 v28 v13 _ _ hinv11 h64 h_v28 h_v13 (by ns_tac) (by ns_tac) as ⟨v29, s12, hinv12, h_v29⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v23 h_v27 dropping h_v13 h_v28 hinv11 s11 v13 v28
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v30, s13, hinv13, h_v30⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v23 h_v27 h_v29 dropping hinv12 s12
  store_step with Store.apply_rep s13 v29 v30 _ _ hinv13 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s14, hinv14, h_v31⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v23 h_v27 dropping h_v29 h_v30 hinv13 s13 v29 v30
  store_step with Store.apply_rep s14 v27 v31 _ _ hinv14 h64 h_v27 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s15, hinv15, h_v32⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v23 dropping h_v27 h_v31 hinv14 s14 v27 v31
  store_step with Store.apply_rep s15 v23 v32 _ _ hinv15 h64 h_v23 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s16, hinv16, h_v33⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 dropping h_v23 h_v32 hinv15 s15 v23 v32
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo_and.construct s16 e_v34 (by rw [he_v34]; exact empty_args) hinv16 h64 as ⟨v34, s17, hinv17, h_v34⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v33 dropping he_v34 hinv16 e_v34 s16
  step as ⟨e_v35, he_v35⟩
  store_step with CtorSpec.eo_or.construct s17 e_v35 (by rw [he_v35]; exact empty_args) hinv17 h64 as ⟨v35, s18, hinv18, h_v35⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v33 h_v34 dropping he_v35 hinv17 e_v35 s17
  store_step with Store.apply_rep s18 v35 v5 _ _ hinv18 h64 h_v35 h_v5 (by ns_tac) (by ns_tac) as ⟨v36, s19, hinv19, h_v36⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v33 h_v34 dropping h_v35 hinv18 s18 v35
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo_or.construct s19 e_v37 (by rw [he_v37]; exact empty_args) hinv19 h64 as ⟨v37, s20, hinv20, h_v37⟩ growing hG carrying h_v5 h_v10 h_v17 h_v20 h_v22 h_v33 h_v34 h_v36 dropping he_v37 hinv19 e_v37 s19
  store_step with Store.apply_rep s20 v37 v20 _ _ hinv20 h64 h_v37 h_v20 (by ns_tac) (by ns_tac) as ⟨v38, s21, hinv21, h_v38⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 h_v34 h_v36 dropping h_v20 h_v37 hinv20 s20 v20 v37
  store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v39, s22, hinv22, h_v39⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 h_v34 h_v36 h_v38 dropping hinv21 s21
  store_step with Store.apply_rep s22 v38 v39 _ _ hinv22 h64 h_v38 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s23, hinv23, h_v40⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 h_v34 h_v36 dropping h_v38 h_v39 hinv22 s22 v38 v39
  store_step with Store.apply_rep s23 v36 v40 _ _ hinv23 h64 h_v36 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s24, hinv24, h_v41⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 h_v34 dropping h_v36 h_v40 hinv23 s23 v36 v40
  store_step with Store.apply_rep s24 v34 v41 _ _ hinv24 h64 h_v34 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s25, hinv25, h_v42⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 dropping h_v34 h_v41 hinv24 s24 v34 v41
  store_step with Store.literal_boolean_spec s25 true hinv25 h64 as ⟨v43, s26, hinv26, h_v43⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 h_v42 dropping hinv25 s25
  store_step with Store.apply_rep s26 v42 v43 _ _ hinv26 h64 h_v42 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s27, hinv27, h_v44⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 h_v33 dropping h_v42 h_v43 hinv26 s26 v42 v43
  store_step with Store.apply_rep s27 v33 v44 _ _ hinv27 h64 h_v33 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s28, hinv28, h_v45⟩ growing hG carrying h_v5 h_v10 h_v17 h_v22 dropping h_v33 h_v44 hinv27 s27 v33 v44
  store_step with Store.apply_rep s28 v22 v45 _ _ hinv28 h64 h_v22 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s29, hinv29, h_v46⟩ growing hG carrying h_v5 h_v10 h_v17 dropping h_v22 h_v45 hinv28 s28 v22 v45
  step as ⟨e_v47, he_v47⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s29 e_v47 (by rw [he_v47]; exact empty_args) hinv29 h64 as ⟨v47, s30, hinv30, h_v47⟩ growing hG carrying h_v5 h_v10 h_v17 h_v46 dropping he_v47 hinv29 e_v47 s29
  store_step with Store.apply_rep s30 v47 v5 _ _ hinv30 h64 h_v47 h_v5 (by ns_tac) (by ns_tac) as ⟨v48, s31, hinv31, h_v48⟩ growing hG carrying h_v10 h_v17 h_v46 dropping h_v47 h_v5 hinv30 s30 v47 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s31 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv31 h64 as ⟨v49, s32, hinv32, h_v49⟩ growing hG carrying h_v10 h_v17 h_v46 h_v48 dropping hinv31 s31
  store_step with Store.apply_rep s32 v48 v49 _ _ hinv32 h64 h_v48 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s33, hinv33, h_v50⟩ growing hG carrying h_v10 h_v17 h_v46 dropping h_v48 h_v49 hinv32 s32 v48 v49
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fite s33 v50 v10 v17 _ _ _ hinv33 h64 (hG.rem hrem) h_v50 h_v10 h_v17 as ⟨v51, s34, hinv34, h_v51⟩ growing hG carrying h_v46 dropping h_v10 h_v17 h_v50 hinv33 s33 v10 v17 v50
  store_step with Store.apply_mk_rep s34 v46 v51 _ _ hinv34 h64 h_v46 h_v51 as ⟨v52, s35, hinv35, h_v52⟩ growing hG carrying dropping h_v46 h_v51 hinv34 s34 v46 v51
  case_done hinv35 hG with h_v52 in EoCases.__bv_mk_bitblast_step_ite.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v9 hn_v10 hn_v12 hn_v13 hn_v16 hn_v17 hn_v19 hn_v20

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_ite.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_ite.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 dropping h_a0 h_v1 h_v5 he_v6 e_v6 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s2 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 dropping h_v2 h_v7 hinv2 s2 v2 v7
  pat_same a1 v8 with h_a1 h_v8 using hinv3 else hinv3 hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s3 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a2 dropping h_a1 h_v8 hinv3 s3 v8
  pat_same a2 v9 with h_a2 h_v9 using hinv4 else hinv4 hG in EoCases.__bv_mk_bitblast_step_ite.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s4 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_a2 h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__bv_mk_bitblast_step_ite.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__bv_mk_bitblast_step_ite` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fite.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __bv_mk_bitblast_step_ite x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_ite.case_0 x_a0 x_a1 x_a2, EoCases.__bv_mk_bitblast_step_ite.case_1 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_ite
  unfold EoCases.__bv_mk_bitblast_step_ite.case_0 EoCases.__bv_mk_bitblast_step_ite.case_1
  logos_eq

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fite s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_ite x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fite.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fite
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 in EoCases.__bv_mk_bitblast_step_ite.case_0 EoCases.__bv_mk_bitblast_step_ite.case_1

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fite.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fite
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 38#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fite s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_ite x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_38 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_38 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fite_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_mul.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__bv_mk_bitblast_step_mul.case_0 x_a0 x_a1 = some (__bv_mk_bitblast_step_mul y0 y1)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_mul.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_mul.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_mul.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_bvmul.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_mul.case_0
  store_step with ih.eo__24bv_5fshift_5fadd_5fmultiplier s1 a1 v5 _ _ hinv1 h64 (hG.rem hrem) h_a1 h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_a1 h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  case_again hinv2 hG with h_v2 h_v7 in EoCases.__bv_mk_bitblast_step_mul.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_mul.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__bv_mk_bitblast_step_mul.case_1 x_a0 x_a1 = some (__bv_mk_bitblast_step_mul y0 y1)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_mul.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_to_z s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0 he_v0 e_v0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 1#u32 (1) (by scalar_tac) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_v0 dropping hinv1 s1
  have h_req_v2 := (show requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s2 v0 v1 a1 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v0 v1 with h_v0 h_v1 using hinv2 hG
    req_stuck h_v0 as hq_v0 using hinv2 hG
    req_done hinv2 hG with h_a1 using hq_v0)
  store_step with h_req_v2 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_req_v2 h_v0 h_v1 hinv2 s2 v0 v1
  case_done hinv3 hG with h_v2 in EoCases.__bv_mk_bitblast_step_mul.case_1 using hn_a0 hn_a1

/-- logos's `__bv_mk_bitblast_step_mul` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fmul.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __bv_mk_bitblast_step_mul x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_mul.case_0 x_a0 x_a1, EoCases.__bv_mk_bitblast_step_mul.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_mul
  unfold EoCases.__bv_mk_bitblast_step_mul.case_0 EoCases.__bv_mk_bitblast_step_mul.case_1
  logos_eq

theorem step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__bv_mk_bitblast_step_mul x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __bv_mk_bitblast_step_mul x_a0 x_a1 = __bv_mk_bitblast_step_mul y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fmul.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__bv_mk_bitblast_step_mul.case_0 EoCases.__bv_mk_bitblast_step_mul.case_1

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_mul x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_mul x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_loop
  step with step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fmul.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fmul
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 39#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul s1 a0 a1) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_mul x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_39 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_39 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shl_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__bv_mk_bitblast_step_shl_rec.case_0 x_a0 x_a1 x_a2 x_a3 = some (__bv_mk_bitblast_step_shl_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shl_rec.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
  have hG := Store.Grows.refl s
  pat_same a3 a2 with h_a3 h_a2 using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec.case_0
  case_done hinv hG with h_a0 in EoCases.__bv_mk_bitblast_step_shl_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shl_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          EoCases.__bv_mk_bitblast_step_shl_rec.case_1 x_a0 x_a1 x_a2 x_a3 = some (__bv_mk_bitblast_step_shl_rec y0 y1 y2 y3)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shl_rec.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v4 h_v5 dropping h_a1 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec.case_1
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_z s1 e_v7 (by rw [he_v7]; rfl) h_a2 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v15 := (show if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s2 v7 a2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_is_neg s2 e_v8 (by rw [he_v8]; rfl) h_a2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v7 he_v8 e_v8 v7
      have h_ite_v12 := (show if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s3 v8 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s3
        rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v8 v8
          ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s3 2#u32 (2) (by scalar_tac) hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v8 v8
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_pow s4 e_v11 (by rw [he_v11]; rfl) h_v10 h_a2 hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v10 he_v11 e_v11 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_9 h_v11)
        · ite_branch hbv_9
          ite_stuck hinv3 hG with hx_9)
      store_step with h_ite_v12 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_ite_v12 h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_8 h_v12)
    · ite_branch hbv_8
      step as ⟨e_v13, he_v13⟩
      store_step with CtorSpec.eo_int_2epow2.construct s2 e_v13 (by rw [he_v13]; exact empty_args) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v7 he_v13 e_v13 v7
      store_step with Store.apply_rep s3 v13 a2 _ _ hinv3 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_v13 v13
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_8 h_v14)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v15 as ⟨v15, s3, hinv3, h_v15⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 dropping h_ite_v15 h_v7 hinv2 s2 v7
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s3 a0 a0 v15 v5 _ _ _ _ hinv3 h64 (hG.rem hrem) h_a0 h_a0 h_v15 h_v5 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying h_a2 h_a3 h_v2 dropping h_a0 h_v15 h_v5 hinv3 s3 v15 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_a2 h_a3 h_v2 h_v16 dropping hinv4 s4
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_add s5 e_v18 (by rw [he_v18]; rfl) h_a2 h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_a3 h_v2 h_v16 dropping h_a2 h_v17 he_v18 hinv5 e_v18 s5 v17
  case_again hinv6 hG with h_v16 h_v2 h_v18 h_a3 in EoCases.__bv_mk_bitblast_step_shl_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's fall-through helpers of `__bv_mk_bitblast_step_shl_rec`, each the program's cases from its first on. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3 =
      firstSome [EoCases.__bv_mk_bitblast_step_shl_rec.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___bv_mk_bitblast_step_shl_rec
  unfold EoCases.__bv_mk_bitblast_step_shl_rec.case_1
  logos_eq_deep

/-- logos's `__bv_mk_bitblast_step_shl_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_shl_rec.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__bv_mk_bitblast_step_shl_rec.case_1 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_shl_rec
  unfold EoCases.__bv_mk_bitblast_step_shl_rec.case_0
  have hn := eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec.helper_1
  logos_eq_deep

theorem step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _), arr.val = [u0, u1, u2, u3] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧
          __bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3 = __bv_mk_bitblast_step_shl_rec y0 y1 y2 y3
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  round_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3
  round_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 in EoCases.__bv_mk_bitblast_step_shl_rec.case_0 EoCases.__bv_mk_bitblast_step_shl_rec.case_1

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 →
      body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 s x_a0 x_a1 x_a2 x_a3 hk hinv hrem h_a0 h_a1 h_a2 h_a3
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_loop
  step with step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 40#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_40 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_40 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s1 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 he_v13 hinv1 e_v13 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by scalar_tac) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_a3 h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  pat_same a2 v14 with h_a2 h_v14 using hinv3 else hinv3 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s3 e_v15 (by rw [he_v15]; exact empty_args) hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a3 h_v2 h_v5 h_v9 h_v12 dropping h_a2 h_v14 he_v15 hinv3 e_v15 s3 v14
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_ite.construct s4 e_v16 (by rw [he_v16]; exact empty_args) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v9 h_v12 h_v15 dropping he_v16 hinv4 e_v16 s4
  store_step with Store.apply_rep s5 v16 a3 _ _ hinv5 h64 h_v16 h_a3 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v9 h_v12 h_v15 dropping h_v16 hinv5 s5 v16
  store_step with Store.apply_rep s6 v17 v12 _ _ hinv6 h64 h_v17 h_v12 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a3 h_v2 h_v5 h_v9 h_v15 dropping h_v12 h_v17 hinv6 s6 v12 v17
  store_step with Store.apply_rep s7 v18 v5 _ _ hinv7 h64 h_v18 h_v5 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_a3 h_v2 h_v9 h_v15 dropping h_v18 h_v5 hinv7 s7 v18 v5
  store_step with Store.apply_rep s8 v15 v19 _ _ hinv8 h64 h_v15 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_a3 h_v2 h_v9 dropping h_v15 h_v19 hinv8 s8 v15 v19
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_a3 h_v2 h_v9 h_v20 dropping hinv9 s9
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s10 v2 v9 v21 a3 _ _ _ _ hinv10 h64 (hG.rem hrem) h_v2 h_v9 h_v21 h_a3 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_v20 dropping h_a3 h_v2 h_v21 h_v9 hinv10 s10 v2 v21 v9
  store_step with Store.apply_mk_rep s11 v20 v22 _ _ hinv11 h64 h_v20 h_v22 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying dropping h_v20 h_v22 hinv11 s11 v20 v22
  case_done hinv12 hG with h_v23 in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_ite.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  store_step with Store.apply_rep s3 v8 a3 _ _ hinv3 h64 h_v8 h_a3 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v7 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v5 h_v7 dropping h_v10 h_v9 hinv5 s5 v10 v9
  store_step with Store.apply_rep s6 v11 v5 _ _ hinv6 h64 h_v11 h_v5 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v7 dropping h_v11 h_v5 hinv6 s6 v11 v5
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 dropping h_v12 h_v7 hinv7 s7 v12 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s8 1#u32 (-1) (by scalar_tac) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a2 h_a3 h_v2 h_v13 dropping hinv8 s8
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_add s9 e_v15 (by rw [he_v15]; rfl) h_a2 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a3 h_v2 h_v13 dropping h_a2 h_v14 he_v15 hinv9 e_v15 s9 v14
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s10 v2 a1 v15 a3 _ _ _ _ hinv10 h64 (hG.rem hrem) h_v2 h_a1 h_v15 h_a3 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v13 dropping h_a1 h_a3 h_v15 h_v2 hinv10 s10 v15 v2
  store_step with Store.apply_mk_rep s11 v13 v16 _ _ hinv11 h64 h_v13 h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying dropping h_v13 h_v16 hinv11 s11 v13 v16
  case_done hinv12 hG with h_v17 in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__bv_mk_bitblast_step_shl_rec_step` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __bv_mk_bitblast_step_shl_rec_step x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_shl_rec_step
  unfold EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2
  logos_eq

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec_step x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  case_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3 hc0
  case_step with case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 hc1 hc2 in EoCases.__bv_mk_bitblast_step_shl_rec_step.case_0 EoCases.__bv_mk_bitblast_step_shl_rec_step.case_1 EoCases.__bv_mk_bitblast_step_shl_rec_step.case_2

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 41#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_shl_rec_step x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_41 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_41 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shr_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__bv_mk_bitblast_step_shr_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__bv_mk_bitblast_step_shr_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shr_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
  have hG := Store.Grows.refl s
  pat_same a3 a2 with h_a3 h_a2 using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shr_rec.case_0
  case_done hinv hG with h_a0 in EoCases.__bv_mk_bitblast_step_shr_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__bv_mk_bitblast_step_shr_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__bv_mk_bitblast_step_shr_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__bv_mk_bitblast_step_shr_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__bv_mk_bitblast_step_shr_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shr_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__bv_mk_bitblast_step_shr_rec.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40from_5fbools.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a1 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__bv_mk_bitblast_step_shr_rec.case_1
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_z s1 e_v7 (by rw [he_v7]; rfl) h_a2 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v15 := (show if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s2 v7 a2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_is_neg s2 e_v8 (by rw [he_v8]; rfl) h_a2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v7 he_v8 e_v8 v7
      have h_ite_v12 := (show if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s3 v8 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s3
        rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by scalar_tac) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v8 v8
          ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s3 2#u32 (2) (by scalar_tac) hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v8 v8
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_pow s4 e_v11 (by rw [he_v11]; rfl) h_v10 h_a2 hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v10 he_v11 e_v11 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_9 h_v11)
        · ite_branch hbv_9
          ite_stuck hinv3 hG with hx_9)
      store_step with h_ite_v12 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_ite_v12 h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_8 h_v12)
    · ite_branch hbv_8
      step as ⟨e_v13, he_v13⟩
      store_step with CtorSpec.eo_int_2epow2.construct s2 e_v13 (by rw [he_v13]; exact empty_args) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v7 he_v13 e_v13 v7
      store_step with Store.apply_rep s3 v13 a2 _ _ hinv3 h64 h_v13 h_a2 (by ns_tac) (by ns_tac) as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v13 v13
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_8 h_v14)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v15 as ⟨v15, s3, hinv3, h_v15⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_ite_v15 h_v7 hinv2 s2 v7
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep s3 a0 a0 v15 v5 a4 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_a0 h_a0 h_v15 h_v5 h_a4 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying h_a2 h_a3 h_a4 h_v2 dropping h_a0 h_v15 h_v5 hinv3 s3 v15 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by scalar_tac) hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_a2 h_a3 h_a4 h_v2 h_v16 dropping hinv4 s4
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_add s5 e_v18 (by rw [he_v18]; rfl) h_a2 h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_a3 h_a4 h_v2 h_v16 dropping h_a2 h_v17 he_v18 hinv5 e_v18 s5 v17
  case_again hinv6 hG with h_v16 h_v2 h_v18 h_a3 h_a4 in EoCases.__bv_mk_bitblast_step_shr_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's fall-through helpers of `__bv_mk_bitblast_step_shr_rec`, each the program's cases from its first on. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4 =
      firstSome [EoCases.__bv_mk_bitblast_step_shr_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___bv_mk_bitblast_step_shr_rec
  unfold EoCases.__bv_mk_bitblast_step_shr_rec.case_1
  logos_eq_deep

/-- logos's `__bv_mk_bitblast_step_shr_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__bv_mk_bitblast_step_shr_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__bv_mk_bitblast_step_shr_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __bv_mk_bitblast_step_shr_rec
  unfold EoCases.__bv_mk_bitblast_step_shr_rec.case_0
  have hn := eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec.helper_1
  logos_eq_deep

theorem step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          __bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4 = __bv_mk_bitblast_step_shr_rec y0 y1 y2 y3 y4
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv1 hG
  round_step with case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  round_step with case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 in EoCases.__bv_mk_bitblast_step_shr_rec.case_0 EoCases.__bv_mk_bitblast_step_shr_rec.case_1

theorem body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 a4 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 → Represents.rep s a4 x_a4 →
      body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 hk hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_loop
  step with step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 42#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__bv_mk_bitblast_step_shr_rec x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_42 hsem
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
      exact ProgramSem.to_42 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
