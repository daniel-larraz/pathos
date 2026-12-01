module
public import $PROOFS$.Head
public import $CHECKER$
public import $CALC$.Logos
import all $CALC$.Logos
public import $CALC$.SmtTranslate
import all $CALC$.SmtTranslate
public import $CALC$.SmtModel
import all $CALC$.SmtModel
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

theorem case_0_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_seq_2enth.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_0
  store_step with ih.eo__24is_5fseq_5fconst s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  have h_req_v14 := (show requires_0_eo__24seq_5feval s3 v7 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v7 v8 with h_v7 h_v8 using hinv3 hG
    req_stuck h_v7 as hq_v7 using hinv3 hG
    step as ⟨e_v9, he_v9⟩
    store_step with CtorSpec.eo_str_2e_2b_2b.construct s3 e_v9 (by rw [he_v9]; exact empty_args) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
    step as ⟨e_v10, he_v10⟩
    store_step with CtorSpec.eo_str_2e_2b_2b.construct s4 e_v10 (by rw [he_v10]; exact empty_args) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping he_v10 hinv4 e_v10 s4
    step as ⟨e_v11, he_v11⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v11 (by rw [he_v11]; rfl) h_v10 h_v5 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 he_v11 hinv5 e_v11 s5 v10 v5
    step as ⟨e_v12, he_v12⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s6 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 h_v2 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 h_v2 h_v9 he_v12 hinv6 e_v12 s6 v11 v2 v9
    store_step with ih.eo__24seq_5felement_5fof_5funit s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 hinv7 s7 v12
    req_done hinv8 hG with h_v13 using hq_v7)
  store_step with h_req_v14 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_req_v14 h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv9 hG with h_v14 in EoCases.__seq_eval.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_str_2elen.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_1
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s2 e_v5 (by rw [he_v5]; rfl) h_v4 h_v2 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv2 e_v5 s2 v2 v4
  store_step with ih.eo__24str_5fvalue_5flen s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v5 hinv3 s3 v5
  case_done hinv4 hG with h_v6 in EoCases.__seq_eval.case_1 using hn_a0 hn_v1 hn_v2

theorem case_2_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping he_v8 hinv2 e_v8 s2
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s3 e_v9 (by rw [he_v9]; exact empty_args) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping he_v9 hinv3 e_v9 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_v5 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v7 h_v8 dropping h_v5 h_v9 he_v10 hinv4 e_v10 s4 v5 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v11 (by rw [he_v11]; exact empty_args) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v7 h_v8 h_v10 dropping he_v11 hinv5 e_v11 s5
  store_step with ih.eo__24seq_5feval s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v7 h_v8 h_v10 h_v11 dropping h_v2 hinv6 s6 v2
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v7 h_v8 h_v10 dropping h_v11 h_v12 he_v13 hinv7 e_v13 s7 v11 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v8 h_v10 h_v13 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v7 dropping h_v10 h_v13 h_v8 he_v14 hinv8 e_v14 s8 v10 v13 v8
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s9 e_v15 (by rw [he_v15]; rfl) h_v7 h_v14 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying dropping h_v14 h_v7 he_v15 hinv9 e_v15 s9 v14 v7
  case_done hinv10 hG with h_v15 in EoCases.__seq_eval.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_3_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_3
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__seq_eval.case_3
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2esubstr.construct s e_v9 (by rw [he_v9]; exact empty_args) hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 he_v9 e_v9 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_3
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 he_v10 hinv1 e_v10 s1 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_add s2 e_v11 (by rw [he_v11]; rfl) h_v5 h_v2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping he_v11 hinv2 e_v11 s2
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_is_neg s3 e_v12 (by rw [he_v12]; rfl) h_v11 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v11 he_v12 hinv3 e_v12 s3 v11
  have h_ite_v21 := (show if_2_eo__24seq_5feval s4 v12 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
    · ite_branch hbv_13
      step as ⟨e_v13, he_v13⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s4 e_v13 (by rw [he_v13]; exact empty_args) hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v12 he_v13 e_v13 v12
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v14 (by rw [he_v14]; rfl) h_v13 h_v8 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v13 he_v14 e_v14 v13
      store_step with ih.eo__24eo_5ftypeof s6 v14 _ hinv6 h64 (hG.rem hrem) h_v14 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v14 v14
      step as ⟨e_v16, he_v16⟩
      store_step with CtorSpec.eo_seq_2eempty.construct s7 e_v16 (by rw [he_v16]; rfl) h_v15 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v15 he_v16 e_v16 v15
      ite_done hinv8 hG with (eo_ite_true_rep _ hx_13 h_v16)
    · ite_branch hbv_13
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_add s4 e_v17 (by rw [he_v17]; rfl) h_v5 h_v2 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v5 h_v8 h_v10 dropping h_v12 h_v2 he_v17 e_v17 v12 v2
      step as ⟨e_v18, he_v18⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v18 (by rw [he_v18]; exact empty_args) hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_v5 h_v8 h_v10 h_v17 dropping he_v18 e_v18
      step as ⟨e_v19, he_v19⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v19 (by rw [he_v19]; rfl) h_v18 h_v8 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v5 h_v10 h_v17 dropping h_v18 h_v8 he_v19 e_v19 v18 v8
      store_step with ih.eo__24seq_5fsubsequence_5frec s7 v5 v17 v19 _ _ _ hinv7 h64 (hG.rem hrem) h_v5 h_v17 h_v19 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_v10 dropping h_v17 h_v19 h_v5 hinv7 s7 v17 v19 v5
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_13 h_v20)
    · ite_branch hbv_13
      ite_stuck hinv4 hG with hx_13)
  store_step with h_ite_v21 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_v10 dropping h_ite_v21 h_v12 h_v2 h_v5 h_v8 hinv4 s4 v12 v2 v5 v8
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s5 e_v22 (by rw [he_v22]; rfl) h_v10 h_v21 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying dropping h_v10 h_v21 he_v22 hinv5 e_v22 s5 v10 v21
  case_done hinv6 hG with h_v22 in EoCases.__seq_eval.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_4_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2econtains.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_4
  store_step with ih.eo__24is_5fseq_5fconst s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  have h_req_v20 := (show requires_4_eo__24seq_5feval s3 v7 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_4_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v7 v8 with h_v7 h_v8 using hinv3 hG
    req_stuck h_v7 as hq_v7 using hinv3 hG
    store_step with ih.eo__24is_5fseq_5fconst s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
    store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
    have h_req_v19 := (show requires_3_eo__24seq_5feval s5 v9 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_3_eo__24seq_5feval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s5
      req_same v9 v10 with h_v9 h_v10 using hinv5 hG
      req_stuck h_v9 as hq_v9 using hinv5 hG
      step as ⟨e_v11, he_v11⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v11 (by rw [he_v11]; exact empty_args) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v12 (by rw [he_v12]; rfl) h_v11 h_v5 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 dropping h_v11 h_v5 he_v12 hinv6 e_v12 s6 v11 v5
      step as ⟨e_v13, he_v13⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s7 e_v13 (by rw [he_v13]; exact empty_args) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v12 dropping he_v13 hinv7 e_v13 s7
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v13 h_v2 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v12 dropping h_v13 h_v2 he_v14 hinv8 e_v14 s8 v13 v2
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v12 h_v14 dropping hinv9 s9
      store_step with ih.eo__24seq_5ffind s10 v12 v14 v15 _ _ _ hinv10 h64 (hG.rem hrem) h_v12 h_v14 h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v12 h_v14 h_v15 hinv10 s10 v12 v14 v15
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_is_neg s11 e_v17 (by rw [he_v17]; rfl) h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying dropping h_v16 he_v17 hinv11 e_v17 s11 v16
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_not s12 e_v18 (by rw [he_v18]; rfl) h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying dropping h_v17 he_v18 hinv12 e_v18 s12 v17
      req_done hinv13 hG with h_v18 using hq_v9)
    store_step with h_req_v19 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying dropping h_req_v19 h_v10 h_v2 h_v5 h_v9 hinv5 s5 v10 v2 v5 v9
    req_done hinv14 hG with h_v19 using hq_v7)
  store_step with h_req_v20 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying dropping h_req_v20 h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv15 hG with h_v20 in EoCases.__seq_eval.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_5_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_5
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__seq_eval.case_5
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2ereplace.construct s e_v9 (by rw [he_v9]; exact empty_args) hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 he_v9 e_v9 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_5
  store_step with ih.eo__24is_5fseq_5fconst s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  have h_req_v72 := (show requires_10_eo__24seq_5feval s3 v10 v11 v5 v8 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_10_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v10 v11 with h_v10 h_v11 using hinv3 hG
    req_stuck h_v10 as hq_v10 using hinv3 hG
    store_step with ih.eo__24is_5fseq_5fconst s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 hinv3 s3 v10 v11
    store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping hinv4 s4
    have h_req_v71 := (show requires_9_eo__24seq_5feval s5 v12 v13 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_9_eo__24seq_5feval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s5
      req_same v12 v13 with h_v12 h_v13 using hinv5 hG
      req_stuck h_v12 as hq_v12 using hinv5 hG
      step as ⟨e_v14, he_v14⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v14 (by rw [he_v14]; exact empty_args) hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v15 (by rw [he_v15]; rfl) h_v14 h_v8 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 he_v15 hinv6 e_v15 s6 v14
      step as ⟨e_v16, he_v16⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s7 e_v16 (by rw [he_v16]; exact empty_args) hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v15 dropping he_v16 hinv7 e_v16 s7
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v17 (by rw [he_v17]; rfl) h_v16 h_v5 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 h_v15 dropping h_v16 he_v17 hinv8 e_v17 s8 v16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by scalar_tac) hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v15 h_v17 dropping hinv9 s9
      store_step with ih.eo__24seq_5ffind s10 v15 v17 v18 _ _ _ hinv10 h64 (hG.rem hrem) h_v15 h_v17 h_v18 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 h_v17 h_v18 hinv10 s10 v15 v17 v18
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_is_neg s11 e_v20 (by rw [he_v20]; rfl) h_v19 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v19 he_v20 hinv11 e_v20 s11 v19
      have h_ite_v70 := (show if_8_eo__24seq_5feval s12 v20 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_8_eo__24seq_5feval
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s12
        rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
        · ite_branch hbv_21
          ite_done hinv12 hG with (eo_ite_true_rep _ hx_21 h_v8)
        · ite_branch hbv_21
          step as ⟨e_v21, he_v21⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s12 e_v21 (by rw [he_v21]; exact empty_args) hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v20 he_v21 e_v21 v20
          step as ⟨e_v22, he_v22⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s13 e_v22 (by rw [he_v22]; exact empty_args) hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 dropping he_v22 e_v22
          step as ⟨e_v23, he_v23⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s14 e_v23 (by rw [he_v23]; exact empty_args) hinv14 h64 as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping he_v23 e_v23
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s15 e_v24 (by rw [he_v24]; rfl) h_v23 h_v8 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v23 he_v24 e_v24 v23
          step as ⟨e_v25, he_v25⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s16 e_v25 (by rw [he_v25]; exact empty_args) hinv16 h64 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v24 dropping he_v25 hinv16 e_v25 s16
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s17 e_v26 (by rw [he_v26]; rfl) h_v25 h_v5 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v24 dropping h_v25 he_v26 hinv17 e_v26 s17 v25
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by scalar_tac) hinv18 h64 as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v24 h_v26 dropping hinv18 s18
          store_step with ih.eo__24seq_5ffind s19 v24 v26 v27 _ _ _ hinv19 h64 (hG.rem hrem) h_v24 h_v26 h_v27 as ⟨v28, s20, hinv20, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v24 h_v26 h_v27 hinv19 s19 v24 v26 v27
          step as ⟨e_v29, he_v29⟩
          store_step with Store.builtin_spec_is_neg s20 e_v29 (by rw [he_v29]; rfl) h_v28 hinv20 h64 as ⟨v29, s21, hinv21, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v28 he_v29 hinv20 e_v29 s20 v28
          have h_ite_v44 := (show if_5_eo__24seq_5feval s21 v29 v8 v5 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_5_eo__24seq_5feval
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s21
            rcases Store.boolean_value_term h_v29 with ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩
            · ite_branch hbv_30
              step as ⟨e_v30, he_v30⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s21 e_v30 (by rw [he_v30]; exact empty_args) hinv21 h64 as ⟨v30, s22, hinv22, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v29 he_v30 e_v30 v29
              step as ⟨e_v31, he_v31⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v31 (by rw [he_v31]; rfl) h_v30 h_v8 hinv22 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v31, s23, hinv23, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v30 he_v31 e_v31 v30
              store_step with ih.eo__24eo_5ftypeof s23 v31 _ hinv23 h64 (hG.rem hrem) h_v31 as ⟨v32, s24, hinv24, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v31 v31
              step as ⟨e_v33, he_v33⟩
              store_step with CtorSpec.eo_seq_2eempty.construct s24 e_v33 (by rw [he_v33]; rfl) h_v32 hinv24 h64 as ⟨v33, s25, hinv25, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v32 he_v33 e_v33 v32
              ite_done hinv25 hG with (eo_ite_true_rep _ hx_30 h_v33)
            · ite_branch hbv_30
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s21 0#u32 (0) (by scalar_tac) hinv21 h64 as ⟨v34, s22, hinv22, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v29 v29
              step as ⟨e_v35, he_v35⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v35 (by rw [he_v35]; exact empty_args) hinv22 h64 as ⟨v35, s23, hinv23, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 dropping he_v35 e_v35
              step as ⟨e_v36, he_v36⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v36 (by rw [he_v36]; rfl) h_v35 h_v8 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v36, s24, hinv24, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 dropping h_v35 he_v36 e_v36 v35
              step as ⟨e_v37, he_v37⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v37 (by rw [he_v37]; exact empty_args) hinv24 h64 as ⟨v37, s25, hinv25, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 h_v36 dropping he_v37 e_v37
              step as ⟨e_v38, he_v38⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v38 (by rw [he_v38]; rfl) h_v37 h_v5 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v38, s26, hinv26, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 h_v36 dropping h_v37 he_v38 e_v38 v37
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by scalar_tac) hinv26 h64 as ⟨v39, s27, hinv27, h_v39⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 h_v36 h_v38 dropping
              store_step with ih.eo__24seq_5ffind s27 v36 v38 v39 _ _ _ hinv27 h64 (hG.rem hrem) h_v36 h_v38 h_v39 as ⟨v40, s28, hinv28, h_v40⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 dropping h_v36 h_v38 h_v39 v36 v38 v39
              step as ⟨e_v41, he_v41⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v41 (by rw [he_v41]; exact empty_args) hinv28 h64 as ⟨v41, s29, hinv29, h_v41⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 h_v40 dropping he_v41 e_v41
              step as ⟨e_v42, he_v42⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s29 e_v42 (by rw [he_v42]; rfl) h_v41 h_v8 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v42, s30, hinv30, h_v42⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v34 h_v40 dropping h_v41 he_v42 e_v42 v41
              store_step with ih.eo__24seq_5fsubsequence_5frec s30 v34 v40 v42 _ _ _ hinv30 h64 (hG.rem hrem) h_v34 h_v40 h_v42 as ⟨v43, s31, hinv31, h_v43⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_v34 h_v40 h_v42 v34 v40 v42
              ite_done hinv31 hG with (eo_ite_false_rep _ hx_30 h_v43)
            · ite_branch hbv_30
              ite_stuck hinv21 hG with hx_30)
          store_step with h_ite_v44 as ⟨v44, s22, hinv22, h_v44⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 dropping h_ite_v44 h_v29 hinv21 s21 v29
          step as ⟨e_v45, he_v45⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v45 (by rw [he_v45]; exact empty_args) hinv22 h64 as ⟨v45, s23, hinv23, h_v45⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v44 dropping he_v45 hinv22 e_v45 s22
          step as ⟨e_v46, he_v46⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v46 (by rw [he_v46]; exact empty_args) hinv23 h64 as ⟨v46, s24, hinv24, h_v46⟩ growing hG carrying h_v2 h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 dropping he_v46 hinv23 e_v46 s23
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v47 (by rw [he_v47]; rfl) h_v46 h_v2 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v47, s25, hinv25, h_v47⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 dropping h_v2 h_v46 he_v47 hinv24 e_v47 s24 v2 v46
          store_step with ih.eo__24str_5fvalue_5flen s25 v8 _ hinv25 h64 (hG.rem hrem) h_v8 as ⟨v48, s26, hinv26, h_v48⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping hinv25 s25
          step as ⟨e_v49, he_v49⟩
          store_step with Store.builtin_spec_is_neg s26 e_v49 (by rw [he_v49]; rfl) h_v48 hinv26 h64 as ⟨v49, s27, hinv27, h_v49⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v48 he_v49 hinv26 e_v49 s26 v48
          have h_ite_v66 := (show if_6_eo__24seq_5feval s27 v49 v8 v5 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_6_eo__24seq_5feval
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s27
            rcases Store.boolean_value_term h_v49 with ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩
            · ite_branch hbv_50
              step as ⟨e_v50, he_v50⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s27 e_v50 (by rw [he_v50]; exact empty_args) hinv27 h64 as ⟨v50, s28, hinv28, h_v50⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v49 he_v50 e_v50 v49
              step as ⟨e_v51, he_v51⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v51 (by rw [he_v51]; rfl) h_v50 h_v8 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v51, s29, hinv29, h_v51⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v50 he_v51 e_v51 v50
              store_step with ih.eo__24eo_5ftypeof s29 v51 _ hinv29 h64 (hG.rem hrem) h_v51 as ⟨v52, s30, hinv30, h_v52⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v51 v51
              step as ⟨e_v53, he_v53⟩
              store_step with CtorSpec.eo_seq_2eempty.construct s30 e_v53 (by rw [he_v53]; rfl) h_v52 hinv30 h64 as ⟨v53, s31, hinv31, h_v53⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v52 he_v53 e_v53 v52
              ite_done hinv31 hG with (eo_ite_true_rep _ hx_50 h_v53)
            · ite_branch hbv_50
              step as ⟨e_v54, he_v54⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s27 e_v54 (by rw [he_v54]; exact empty_args) hinv27 h64 as ⟨v54, s28, hinv28, h_v54⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v49 he_v54 e_v54 v49
              step as ⟨e_v55, he_v55⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v55 (by rw [he_v55]; rfl) h_v54 h_v8 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v55, s29, hinv29, h_v55⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v54 he_v55 e_v55 v54
              step as ⟨e_v56, he_v56⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v56 (by rw [he_v56]; exact empty_args) hinv29 h64 as ⟨v56, s30, hinv30, h_v56⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v55 dropping he_v56 e_v56
              step as ⟨e_v57, he_v57⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v57 (by rw [he_v57]; rfl) h_v56 h_v5 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s31, hinv31, h_v57⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v55 dropping h_v56 he_v57 e_v57 v56
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by scalar_tac) hinv31 h64 as ⟨v58, s32, hinv32, h_v58⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v55 h_v57 dropping
              store_step with ih.eo__24seq_5ffind s32 v55 v57 v58 _ _ _ hinv32 h64 (hG.rem hrem) h_v55 h_v57 h_v58 as ⟨v59, s33, hinv33, h_v59⟩ growing hG carrying h_v5 h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v55 h_v57 h_v58 hinv32 s32 v55 v57 v58
              store_step with ih.eo__24str_5fvalue_5flen s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v60, s34, hinv34, h_v60⟩ growing hG carrying h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v59 dropping h_v5 hinv33 s33 v5
              step as ⟨e_v61, he_v61⟩
              store_step with Store.builtin_spec_add s34 e_v61 (by rw [he_v61]; rfl) h_v59 h_v60 hinv34 h64 as ⟨v61, s35, hinv35, h_v61⟩ growing hG carrying h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v59 h_v60 he_v61 hinv34 e_v61 s34 v59 v60
              store_step with ih.eo__24str_5fvalue_5flen s35 v8 _ hinv35 h64 (hG.rem hrem) h_v8 as ⟨v62, s36, hinv36, h_v62⟩ growing hG carrying h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v61 dropping hinv35 s35
              step as ⟨e_v63, he_v63⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s36 e_v63 (by rw [he_v63]; exact empty_args) hinv36 h64 as ⟨v63, s37, hinv37, h_v63⟩ growing hG carrying h_v8 h_v21 h_v22 h_v44 h_v45 h_v47 h_v61 h_v62 dropping he_v63 hinv36 e_v63 s36
              step as ⟨e_v64, he_v64⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s37 e_v64 (by rw [he_v64]; rfl) h_v63 h_v8 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v64, s38, hinv38, h_v64⟩ growing hG carrying h_v21 h_v22 h_v44 h_v45 h_v47 h_v61 h_v62 dropping h_v63 h_v8 he_v64 hinv37 e_v64 s37 v63 v8
              store_step with ih.eo__24seq_5fsubsequence_5frec s38 v61 v62 v64 _ _ _ hinv38 h64 (hG.rem hrem) h_v61 h_v62 h_v64 as ⟨v65, s39, hinv39, h_v65⟩ growing hG carrying h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_v61 h_v62 h_v64 hinv38 s38 v61 v62 v64
              ite_done hinv39 hG with (eo_ite_false_rep _ hx_50 h_v65)
            · ite_branch hbv_50
              ite_stuck hinv27 hG with hx_50)
          store_step with h_ite_v66 as ⟨v66, s28, hinv28, h_v66⟩ growing hG carrying h_v21 h_v22 h_v44 h_v45 h_v47 dropping h_ite_v66 h_v49 h_v5 h_v8 hinv27 s27 v49 v5 v8
          step as ⟨e_v67, he_v67⟩
          store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s28 e_v67 (by rw [he_v67]; rfl) h_v45 h_v47 h_v66 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v67, s29, hinv29, h_v67⟩ growing hG carrying h_v21 h_v22 h_v44 dropping h_v45 h_v47 h_v66 he_v67 hinv28 e_v67 s28 v45 v47 v66
          step as ⟨e_v68, he_v68⟩
          store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s29 e_v68 (by rw [he_v68]; rfl) h_v22 h_v44 h_v67 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v68, s30, hinv30, h_v68⟩ growing hG carrying h_v21 dropping h_v22 h_v44 h_v67 he_v68 hinv29 e_v68 s29 v22 v44 v67
          step as ⟨e_v69, he_v69⟩
          store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s30 e_v69 (by rw [he_v69]; rfl) h_v21 h_v68 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v69, s31, hinv31, h_v69⟩ growing hG carrying dropping h_v21 h_v68 he_v69 hinv30 e_v69 s30 v21 v68
          ite_done hinv31 hG with (eo_ite_false_rep _ hx_21 h_v69)
        · ite_branch hbv_21
          ite_stuck hinv12 hG with hx_21)
      store_step with h_ite_v70 as ⟨v70, s13, hinv13, h_v70⟩ growing hG carrying dropping h_ite_v70 h_v2 h_v20 h_v5 h_v8 hinv12 s12 v2 v20 v5 v8
      req_done hinv13 hG with h_v70 using hq_v12)
    store_step with h_req_v71 as ⟨v71, s14, hinv14, h_v71⟩ growing hG carrying dropping h_req_v71 h_v12 h_v13 h_v2 h_v5 h_v8 hinv5 s5 v12 v13 v2 v5 v8
    req_done hinv14 hG with h_v71 using hq_v10)
  store_step with h_req_v72 as ⟨v72, s15, hinv15, h_v72⟩ growing hG carrying dropping h_req_v72 h_v10 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v10 v11 v2 v5 v8
  case_done hinv15 hG with h_v72 in EoCases.__seq_eval.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_6_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_6
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__seq_eval.case_6
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2ereplace_5fall.construct s e_v9 (by rw [he_v9]; exact empty_args) hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 he_v9 e_v9 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_6
  store_step with ih.eo__24is_5fseq_5fconst s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  have h_req_v27 := (show requires_12_eo__24seq_5feval s3 v10 v11 v5 v8 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_12_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v10 v11 with h_v10 h_v11 using hinv3 hG
    req_stuck h_v10 as hq_v10 using hinv3 hG
    store_step with ih.eo__24str_5fvalue_5flen s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 hinv3 s3 v10 v11
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping hinv4 s4
    step as ⟨e_v14, he_v14⟩
    store_step with Store.builtin_spec_eq s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
    have h_ite_v26 := (show if_11_eo__24seq_5feval s6 v14 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_11_eo__24seq_5feval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s6
      rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
      · ite_branch hbv_15
        ite_done hinv6 hG with (eo_ite_true_rep _ hx_15 h_v8)
      · ite_branch hbv_15
        step as ⟨e_v15, he_v15⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v15 (by rw [he_v15]; exact empty_args) hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 he_v15 e_v15 v14
        step as ⟨e_v16, he_v16⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s7 e_v16 (by rw [he_v16]; exact empty_args) hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v15 dropping he_v16 e_v16
        step as ⟨e_v17, he_v17⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v17 (by rw [he_v17]; rfl) h_v16 h_v8 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v15 dropping h_v16 h_v8 he_v17 e_v17 v16 v8
        step as ⟨e_v18, he_v18⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s9 e_v18 (by rw [he_v18]; exact empty_args) hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v15 h_v17 dropping he_v18 hinv9 e_v18 s9
        step as ⟨e_v19, he_v19⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s10 e_v19 (by rw [he_v19]; rfl) h_v18 h_v5 hinv10 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 h_v15 h_v17 dropping h_v18 he_v19 hinv10 e_v19 s10 v18
        step as ⟨e_v20, he_v20⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s11 e_v20 (by rw [he_v20]; exact empty_args) hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 h_v15 h_v17 h_v19 dropping he_v20 hinv11 e_v20 s11
        step as ⟨e_v21, he_v21⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s12 e_v21 (by rw [he_v21]; rfl) h_v20 h_v2 hinv12 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v5 h_v15 h_v17 h_v19 dropping h_v2 h_v20 he_v21 hinv12 e_v21 s12 v2 v20
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by scalar_tac) hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v5 h_v15 h_v17 h_v19 h_v21 dropping hinv13 s13
        store_step with ih.eo__24str_5fvalue_5flen s14 v5 _ hinv14 h64 (hG.rem hrem) h_v5 as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v15 h_v17 h_v19 h_v21 h_v22 dropping h_v5 hinv14 s14 v5
        store_step with ih.eo__24seq_5feval_5freplace_5fall_5frec s15 v17 v19 v21 v22 v23 _ _ _ _ _ hinv15 h64 (hG.rem hrem) h_v17 h_v19 h_v21 h_v22 h_v23 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v15 dropping h_v17 h_v19 h_v21 h_v22 h_v23 hinv15 s15 v17 v19 v21 v22 v23
        step as ⟨e_v25, he_v25⟩
        store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s16 e_v25 (by rw [he_v25]; rfl) h_v15 h_v24 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying dropping h_v15 h_v24 he_v25 hinv16 e_v25 s16 v15 v24
        ite_done hinv17 hG with (eo_ite_false_rep _ hx_15 h_v25)
      · ite_branch hbv_15
        ite_stuck hinv6 hG with hx_15)
    store_step with h_ite_v26 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying dropping h_ite_v26 h_v14 h_v2 h_v5 h_v8 hinv6 s6 v14 v2 v5 v8
    req_done hinv7 hG with h_v26 using hq_v10)
  store_step with h_req_v27 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying dropping h_req_v27 h_v10 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v10 v11 v2 v5 v8
  case_done hinv8 hG with h_v27 in EoCases.__seq_eval.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_7_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_7
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__seq_eval.case_7
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2eindexof.construct s e_v9 (by rw [he_v9]; exact empty_args) hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 he_v9 e_v9 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_7
  store_step with ih.eo__24is_5fseq_5fconst s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  have h_req_v33 := (show requires_16_eo__24seq_5feval s3 v10 v11 v2 v8 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_16_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v10 v11 with h_v10 h_v11 using hinv3 hG
    req_stuck h_v10 as hq_v10 using hinv3 hG
    step as ⟨e_v12, he_v12⟩
    store_step with Store.builtin_spec_is_neg s3 e_v12 (by rw [he_v12]; rfl) h_v2 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 he_v12 hinv3 e_v12 s3 v10 v11
    have h_ite_v32 := (show if_15_eo__24seq_5feval s4 v12 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_15_eo__24seq_5feval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
      · ite_branch hbv_13
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by scalar_tac) hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 v12
        ite_done hinv5 hG with (eo_ite_true_rep _ hx_13 h_v13)
      · ite_branch hbv_13
        store_step with ih.eo__24str_5fvalue_5flen s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 v12
        step as ⟨e_v15, he_v15⟩
        store_step with Store.builtin_spec_gt s5 e_v15 (by rw [he_v15]; rfl) h_v2 h_v14 hinv5 h64 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 he_v15 e_v15 v14
        have h_ite_v31 := (show if_14_eo__24seq_5feval s6 v15 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_14_eo__24seq_5feval
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s6
          rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
          · ite_branch hbv_16
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by scalar_tac) hinv6 h64 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 v15
            ite_done hinv7 hG with (eo_ite_true_rep _ hx_16 h_v16)
          · ite_branch hbv_16
            store_step with ih.eo__24str_5fvalue_5flen s6 v8 _ hinv6 h64 (hG.rem hrem) h_v8 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 v15
            step as ⟨e_v18, he_v18⟩
            store_step with Store.builtin_spec_is_neg s7 e_v18 (by rw [he_v18]; rfl) h_v17 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v17 he_v18 e_v18 v17
            have h_ite_v27 := (show if_13_eo__24seq_5feval s8 v18 v8 v2 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_13_eo__24seq_5feval
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s8
              rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
              · ite_branch hbv_19
                step as ⟨e_v19, he_v19⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s8 e_v19 (by rw [he_v19]; exact empty_args) hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v18 he_v19 e_v19 v18
                step as ⟨e_v20, he_v20⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v20 (by rw [he_v20]; rfl) h_v19 h_v8 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v19 he_v20 e_v20 v19
                store_step with ih.eo__24eo_5ftypeof s10 v20 _ hinv10 h64 (hG.rem hrem) h_v20 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v20 v20
                step as ⟨e_v22, he_v22⟩
                store_step with CtorSpec.eo_seq_2eempty.construct s11 e_v22 (by rw [he_v22]; rfl) h_v21 hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v21 he_v22 e_v22 v21
                ite_done hinv12 hG with (eo_ite_true_rep _ hx_19 h_v22)
              · ite_branch hbv_19
                store_step with ih.eo__24str_5fvalue_5flen s8 v8 _ hinv8 h64 (hG.rem hrem) h_v8 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v18 v18
                step as ⟨e_v24, he_v24⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s9 e_v24 (by rw [he_v24]; exact empty_args) hinv9 h64 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v23 dropping he_v24 e_v24
                step as ⟨e_v25, he_v25⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s10 e_v25 (by rw [he_v25]; rfl) h_v24 h_v8 hinv10 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v2 h_v5 h_v23 dropping h_v24 h_v8 he_v25 e_v25 v24 v8
                store_step with ih.eo__24seq_5fsubsequence_5frec s11 v2 v23 v25 _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v23 h_v25 as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v25 v23 v25
                ite_done hinv12 hG with (eo_ite_false_rep _ hx_19 h_v26)
              · ite_branch hbv_19
                ite_stuck hinv8 hG with hx_19)
            store_step with h_ite_v27 as ⟨v27, s9, hinv9, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v27 h_v18 h_v8 hinv8 s8 v18 v8
            step as ⟨e_v28, he_v28⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s9 e_v28 (by rw [he_v28]; exact empty_args) hinv9 h64 as ⟨v28, s10, hinv10, h_v28⟩ growing hG carrying h_v2 h_v5 h_v27 dropping he_v28 hinv9 e_v28 s9
            step as ⟨e_v29, he_v29⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s10 e_v29 (by rw [he_v29]; rfl) h_v28 h_v5 hinv10 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v29, s11, hinv11, h_v29⟩ growing hG carrying h_v2 h_v27 dropping h_v28 h_v5 he_v29 hinv10 e_v29 s10 v28 v5
            store_step with ih.eo__24seq_5ffind s11 v27 v29 v2 _ _ _ hinv11 h64 (hG.rem hrem) h_v27 h_v29 h_v2 as ⟨v30, s12, hinv12, h_v30⟩ growing hG carrying dropping h_v2 h_v27 h_v29 hinv11 s11 v2 v27 v29
            ite_done hinv12 hG with (eo_ite_false_rep _ hx_16 h_v30)
          · ite_branch hbv_16
            ite_stuck hinv6 hG with hx_16)
        store_step with h_ite_v31 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying dropping h_ite_v31 h_v15 h_v2 h_v5 h_v8 v15 v2 v5 v8
        ite_done hinv7 hG with (eo_ite_false_rep _ hx_13 h_v31)
      · ite_branch hbv_13
        ite_stuck hinv4 hG with hx_13)
    store_step with h_ite_v32 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying dropping h_ite_v32 h_v12 h_v2 h_v5 h_v8 hinv4 s4 v12 v2 v5 v8
    req_done hinv5 hG with h_v32 using hq_v10)
  store_step with h_req_v33 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying dropping h_req_v33 h_v10 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v10 v11 v2 v5 v8
  case_done hinv6 hG with h_v33 in EoCases.__seq_eval.case_7 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

theorem case_8_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_8_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_8
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2eprefixof.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_8
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v8 hinv2 e_v8 s2 v5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s3 e_v9 (by rw [he_v9]; exact empty_args) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v8 dropping he_v9 hinv3 e_v9 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v9 h_v2 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v2 h_v9 he_v10 hinv4 e_v10 s4 v2 v9
  store_step with ih.eo__24seq_5fis_5fprefix s5 v8 v10 _ _ hinv5 h64 (hG.rem hrem) h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v8 hinv5 s5 v10 v8
  case_done hinv6 hG with h_v11 in EoCases.__seq_eval.case_8 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_9_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_9_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_9
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2esuffixof.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_9
  store_step with ih.eo__24is_5fseq_5fconst s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  have h_req_v21 := (show requires_18_eo__24seq_5feval s3 v7 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_18_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v7 v8 with h_v7 h_v8 using hinv3 hG
    req_stuck h_v7 as hq_v7 using hinv3 hG
    store_step with ih.eo__24is_5fseq_5fconst s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
    store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
    have h_req_v20 := (show requires_17_eo__24seq_5feval s5 v9 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_17_eo__24seq_5feval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s5
      req_same v9 v10 with h_v9 h_v10 using hinv5 hG
      req_stuck h_v9 as hq_v9 using hinv5 hG
      step as ⟨e_v11, he_v11⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v11 (by rw [he_v11]; exact empty_args) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v9 he_v11 hinv5 e_v11 s5 v10 v9
      step as ⟨e_v12, he_v12⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v12 (by rw [he_v12]; exact empty_args) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping he_v12 hinv6 e_v12 s6
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v12 h_v5 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v11 dropping h_v12 h_v5 he_v13 hinv7 e_v13 s7 v12 v5
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v11 h_v13 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 dropping h_v11 h_v13 he_v14 hinv8 e_v14 s8 v11 v13
      step as ⟨e_v15, he_v15⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s9 e_v15 (by rw [he_v15]; exact empty_args) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v14 dropping he_v15 hinv9 e_v15 s9
      step as ⟨e_v16, he_v16⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s10 e_v16 (by rw [he_v16]; exact empty_args) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v14 h_v15 dropping he_v16 hinv10 e_v16 s10
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s11 e_v17 (by rw [he_v17]; rfl) h_v16 h_v2 hinv11 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v2 he_v17 hinv11 e_v17 s11 v16 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s12 e_v18 (by rw [he_v18]; rfl) h_v15 h_v17 hinv12 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v14 dropping h_v15 h_v17 he_v18 hinv12 e_v18 s12 v15 v17
      store_step with ih.eo__24seq_5fis_5fprefix s13 v14 v18 _ _ hinv13 h64 (hG.rem hrem) h_v14 h_v18 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying dropping h_v14 h_v18 hinv13 s13 v14 v18
      req_done hinv14 hG with h_v19 using hq_v9)
    store_step with h_req_v20 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying dropping h_req_v20 h_v10 h_v2 h_v5 h_v9 hinv5 s5 v10 v2 v5 v9
    req_done hinv15 hG with h_v20 using hq_v7)
  store_step with h_req_v21 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying dropping h_req_v21 h_v2 h_v5 h_v7 h_v8 hinv3 s3 v2 v5 v7 v8
  case_done hinv16 hG with h_v21 in EoCases.__seq_eval.case_9 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_10_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_10_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_10
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval.case_10
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2eat.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_10
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by scalar_tac) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_v2 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_neg s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  have h_ite_v20 := (show if_19_eo__24seq_5feval s5 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_19_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      step as ⟨e_v11, he_v11⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v11 (by rw [he_v11]; exact empty_args) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 he_v11 e_v11 v10
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v12 (by rw [he_v12]; rfl) h_v11 h_v5 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 he_v12 e_v12 v11
      store_step with ih.eo__24eo_5ftypeof s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v12 v12
      step as ⟨e_v14, he_v14⟩
      store_step with CtorSpec.eo_seq_2eempty.construct s8 e_v14 (by rw [he_v14]; rfl) h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v13 he_v14 e_v14 v13
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_11 h_v14)
    · ite_branch hbv_11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 v10
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_add s6 e_v16 (by rw [he_v16]; rfl) h_v2 h_v15 hinv6 h64 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v15 he_v16 e_v16 v15
      step as ⟨e_v17, he_v17⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s7 e_v17 (by rw [he_v17]; exact empty_args) hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v16 dropping he_v17 e_v17
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v18 (by rw [he_v18]; rfl) h_v17 h_v5 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_v2 h_v7 h_v16 dropping h_v17 h_v5 he_v18 hinv8 e_v18 s8 v17 v5
      store_step with ih.eo__24seq_5fsubsequence_5frec s9 v2 v16 v18 _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v16 h_v18 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v7 dropping h_v16 h_v18 h_v2 hinv9 s9 v16 v18 v2
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_11 h_v19)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v20 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v7 dropping h_ite_v20 h_v10 h_v2 h_v5 hinv5 s5 v10 v2 v5
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s6 e_v21 (by rw [he_v21]; rfl) h_v7 h_v20 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying dropping h_v20 h_v7 he_v21 hinv6 e_v21 s6 v20 v7
  case_done hinv7 hG with h_v21 in EoCases.__seq_eval.case_10 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_11_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_11_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24seq_5feval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval.case_11
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_str_2erev.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__seq_eval.case_11
  store_step with ih.eo__24is_5fseq_5fconst s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  have h_req_v12 := (show requires_20_eo__24seq_5feval s3 v4 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_20_eo__24seq_5feval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v4 v5 with h_v4 h_v5 using hinv3 hG
    req_stuck h_v4 as hq_v4 using hinv3 hG
    step as ⟨e_v6, he_v6⟩
    store_step with CtorSpec.eo_str_2e_2b_2b.construct s3 e_v6 (by rw [he_v6]; exact empty_args) hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 he_v6 hinv3 e_v6 s3 v4 v5
    step as ⟨e_v7, he_v7⟩
    store_step with CtorSpec.eo_str_2e_2b_2b.construct s4 e_v7 (by rw [he_v7]; exact empty_args) hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping he_v7 hinv4 e_v7 s4
    step as ⟨e_v8, he_v8⟩
    store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v8 (by rw [he_v8]; exact empty_args) hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v6 h_v7 dropping he_v8 hinv5 e_v8 s5
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v9 (by rw [he_v9]; rfl) h_v8 h_v2 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v6 h_v7 dropping h_v2 h_v8 he_v9 hinv6 e_v9 s6 v2 v8
    step as ⟨e_v10, he_v10⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s7 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v6 dropping h_v7 h_v9 he_v10 hinv7 e_v10 s7 v7 v9
    step as ⟨e_v11, he_v11⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s8 e_v11 (by rw [he_v11]; rfl) h_v6 h_v10 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 h_v6 he_v11 hinv8 e_v11 s8 v10 v6
    req_done hinv9 hG with h_v11 using hq_v4)
  store_step with h_req_v12 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying dropping h_req_v12 h_v2 h_v4 h_v5 hinv3 s3 v2 v4 v5
  case_done hinv10 hG with h_v12 in EoCases.__seq_eval.case_11 using hn_a0 hn_v1 hn_v2

theorem case_12_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_12_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_eval.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24seq_5feval
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__seq_eval.case_12 using hn_a0

theorem cases_0_0_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_0 x_a0 = none ∧ EoCases.__seq_eval.case_1 x_a0 = none ∧ EoCases.__seq_eval.case_2 x_a0 = none ∧ EoCases.__seq_eval.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24seq_5feval
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24seq_5feval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] = [] ++ [EoCases.__seq_eval.case_0 x_a0] ++ [EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24seq_5feval_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] = [EoCases.__seq_eval.case_0 x_a0] ++ [EoCases.__seq_eval.case_1 x_a0] ++ [EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24seq_5feval_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] = [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0] ++ [EoCases.__seq_eval.case_2 x_a0] ++ [EoCases.__seq_eval.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24seq_5feval_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] = [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0] ++ [EoCases.__seq_eval.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_4 x_a0 = none ∧ EoCases.__seq_eval.case_5 x_a0 = none ∧ EoCases.__seq_eval.case_6 x_a0 = none ∧ EoCases.__seq_eval.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24seq_5feval
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24seq_5feval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] = [] ++ [EoCases.__seq_eval.case_4 x_a0] ++ [EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_step with case_5_eo__24seq_5feval_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] = [EoCases.__seq_eval.case_4 x_a0] ++ [EoCases.__seq_eval.case_5 x_a0] ++ [EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_4
  group_step with case_6_eo__24seq_5feval_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] = [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0] ++ [EoCases.__seq_eval.case_6 x_a0] ++ [EoCases.__seq_eval.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_4 hl_5
  group_step with case_7_eo__24seq_5feval_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] = [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0] ++ [EoCases.__seq_eval.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_4 hl_5 hl_6
  group_none hinv4 hG with ⟨hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_2_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_8 x_a0 = none ∧ EoCases.__seq_eval.case_9 x_a0 = none ∧ EoCases.__seq_eval.case_10 x_a0 = none ∧ EoCases.__seq_eval.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24seq_5feval
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24seq_5feval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] = [] ++ [EoCases.__seq_eval.case_8 x_a0] ++ [EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with case_9_eo__24seq_5feval_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] = [EoCases.__seq_eval.case_8 x_a0] ++ [EoCases.__seq_eval.case_9 x_a0] ++ [EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with case_10_eo__24seq_5feval_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] = [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0] ++ [EoCases.__seq_eval.case_10 x_a0] ++ [EoCases.__seq_eval.case_11 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with case_11_eo__24seq_5feval_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] = [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0] ++ [EoCases.__seq_eval.case_11 x_a0] ++ [] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_none hinv4 hG with ⟨hl_8, hl_9, hl_10, hl_11⟩

theorem cases_0_3_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_3_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_eval.case_12 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_eval.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24seq_5feval
  have hG := Store.Grows.refl s
  group_step with case_12_eo__24seq_5feval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_12 x_a0] = [] ++ [EoCases.__seq_eval.case_12 x_a0] ++ [] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0
  group_none hinv1 hG with hl_12

/-- logos's `__seq_eval` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5feval.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __seq_eval x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __seq_eval
  unfold EoCases.__seq_eval.case_0 EoCases.__seq_eval.case_1 EoCases.__seq_eval.case_2 EoCases.__seq_eval.case_3 EoCases.__seq_eval.case_4 EoCases.__seq_eval.case_5 EoCases.__seq_eval.case_6 EoCases.__seq_eval.case_7 EoCases.__seq_eval.case_8 EoCases.__seq_eval.case_9 EoCases.__seq_eval.case_10 EoCases.__seq_eval.case_11 EoCases.__seq_eval.case_12
  logos_eq

theorem body_eo__24seq_5feval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24seq_5feval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_eval x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5feval.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24seq_5feval
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24seq_5feval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] = [] ++ [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] ++ [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  body_group_step with cases_0_1_eo__24seq_5feval_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] = [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0] ++ [EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] ++ [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] from rfl)
    otherwise ⟨hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  body_group_step with cases_0_2_eo__24seq_5feval_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] = [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0] ++ [EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] ++ [EoCases.__seq_eval.case_12 x_a0] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_group_step with cases_0_3_eo__24seq_5feval_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0, EoCases.__seq_eval.case_12 x_a0] = [EoCases.__seq_eval.case_0 x_a0, EoCases.__seq_eval.case_1 x_a0, EoCases.__seq_eval.case_2 x_a0, EoCases.__seq_eval.case_3 x_a0, EoCases.__seq_eval.case_4 x_a0, EoCases.__seq_eval.case_5 x_a0, EoCases.__seq_eval.case_6 x_a0, EoCases.__seq_eval.case_7 x_a0, EoCases.__seq_eval.case_8 x_a0, EoCases.__seq_eval.case_9 x_a0, EoCases.__seq_eval.case_10 x_a0, EoCases.__seq_eval.case_11 x_a0] ++ [EoCases.__seq_eval.case_12 x_a0] ++ [] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11
  body_stuck hinv4 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 in EoCases.__seq_eval.case_0 EoCases.__seq_eval.case_1 EoCases.__seq_eval.case_2 EoCases.__seq_eval.case_3 EoCases.__seq_eval.case_4 EoCases.__seq_eval.case_5 EoCases.__seq_eval.case_6 EoCases.__seq_eval.case_7 EoCases.__seq_eval.case_8 EoCases.__seq_eval.case_9 EoCases.__seq_eval.case_10 EoCases.__seq_eval.case_11 EoCases.__seq_eval.case_12

theorem eo__24seq_5feval_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5feval.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24seq_5feval
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 978#u32 _ [a0] rfl
    (fun s1 => body_eo__24seq_5feval s1 a0) (fun s' t => Represents.rep s' t (__seq_eval x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_978 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_978 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5feval_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__seq_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__seq_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__seq_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__seq_eval_replace_all_rec.case_0
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__seq_eval_replace_all_rec.case_0
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Seq.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 h_v4 dropping h_a0 h_v1 he_v5 e_v5 v1
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__seq_eval_replace_all_rec.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_Seq.construct s1 e_v6 (by rw [he_v6]; exact empty_args) hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 dropping h_v3 h_v5 he_v6 hinv1 e_v6 s1 v3 v5
  store_step with Store.apply_rep s2 v6 v4 _ _ hinv2 h64 h_v6 h_v4 (by ns_tac) (by ns_tac) as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv2 s2 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_seq_2eempty.construct s3 e_v8 (by rw [he_v8]; rfl) h_v7 hinv3 h64 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_v7 he_v8 hinv3 e_v8 s3 v7
  case_done hinv4 hG with h_v8 in EoCases.__seq_eval_replace_all_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v3 hn_v4

theorem case_1_eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__seq_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__seq_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__seq_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval_replace_all_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval_replace_all_rec.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval_replace_all_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same a3 v7 with h_a3 h_v7 using hinv2 else hinv2 hG in EoCases.__seq_eval_replace_all_rec.case_1
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_a3 h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v9 hinv4 s4 v9
  store_step with ih.eo__24seq_5fis_5fprefix s5 a1 v10 _ _ hinv5 h64 (hG.rem hrem) h_a1 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v10 hinv5 s5 v10
  have h_ite_v21 := (show if_0_eo__24seq_5feval_5freplace_5fall_5frec s6 v11 a4 v2 a1 a2 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24seq_5feval_5freplace_5fall_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      step as ⟨e_v12, he_v12⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v12 (by rw [he_v12]; exact empty_args) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v11 he_v12 e_v12 v11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s7 1#u32 (-1) (by scalar_tac) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 h_v12 dropping
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_add s8 e_v14 (by rw [he_v14]; rfl) h_a4 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 h_v12 dropping h_v13 he_v14 e_v14 v13
      store_step with ih.eo__24seq_5feval_5freplace_5fall_5frec s9 v2 a1 a2 v14 a4 _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_a1 h_a2 h_v14 h_a4 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 h_v12 dropping h_v14 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v16 (by rw [he_v16]; rfl) h_v12 h_a2 h_v15 hinv10 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v12 h_v15 he_v16 e_v16 v12 v15
      ite_done hinv11 hG with (eo_ite_true_rep _ hx_12 h_v16)
    · ite_branch hbv_12
      step as ⟨e_v17, he_v17⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v17 (by rw [he_v17]; exact empty_args) hinv6 h64 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 dropping h_v11 he_v17 e_v17 v11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 h_v5 h_v17 dropping
      store_step with ih.eo__24seq_5feval_5freplace_5fall_5frec s8 v2 a1 a2 v18 a4 _ _ _ _ _ hinv8 h64 (hG.rem hrem) h_v2 h_a1 h_a2 h_v18 h_a4 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_v5 h_v17 dropping h_a1 h_a2 h_a4 h_v18 h_v2 hinv8 s8 v18 v2
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_cons n ih.eo__24eo_5fis_5flist_5fnil s9 e_v20 (by rw [he_v20]; rfl) h_v17 h_v5 h_v19 (by ns_tac) hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying dropping h_v17 h_v19 h_v5 he_v20 hinv9 e_v20 s9 v17 v19 v5
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_12 h_v20)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying dropping h_a1 h_ite_v21 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v21 in EoCases.__seq_eval_replace_all_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          EoCases.__seq_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some (__seq_eval_replace_all_rec y0 y1 y2 y3 y4)
      | core.result.Result.Ok none => EoCases.__seq_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_eval_replace_all_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_eval_replace_all_rec.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 h_v4 dropping h_a0 h_v1 h_v5 he_v6 e_v6 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_eval_replace_all_rec.case_2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v2 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_add s2 e_v8 (by rw [he_v8]; rfl) h_a3 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_a4 h_v2 dropping h_a3 h_v7 he_v8 hinv2 e_v8 s2 v7
  case_again hinv3 hG with h_v2 h_a1 h_a2 h_v8 h_a4 in EoCases.__seq_eval_replace_all_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__seq_eval_replace_all_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5feval_5freplace_5fall_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_eval_replace_all_rec.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__seq_eval_replace_all_rec.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__seq_eval_replace_all_rec.case_2 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __seq_eval_replace_all_rec
  unfold EoCases.__seq_eval_replace_all_rec.case_0 EoCases.__seq_eval_replace_all_rec.case_1 EoCases.__seq_eval_replace_all_rec.case_2
  logos_eq

theorem step_eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    step_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _) (u3 : Term) (y3 : _) (u4 : Term) (y4 : _), arr.val = [u0, u1, u2, u3, u4] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧ Represents.rep s' u3 y3 ∧ Represents.rep s' u4 y4 ∧
          __seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4 = __seq_eval_replace_all_rec y0 y1 y2 y3 y4
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5feval_5freplace_5fall_5frec.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold step_eo__24seq_5feval_5freplace_5fall_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv1 hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv1 hG
  round_step with case_0_eo__24seq_5feval_5freplace_5fall_5frec_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  round_step with case_1_eo__24seq_5feval_5freplace_5fall_5frec_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  round_step with case_2_eo__24seq_5feval_5freplace_5fall_5frec_spec n ih s3 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 hbud using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2 in EoCases.__seq_eval_replace_all_rec.case_0 EoCases.__seq_eval_replace_all_rec.case_1 EoCases.__seq_eval_replace_all_rec.case_2

theorem body_eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 a3 a4 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 → Represents.rep s a3 x_a3 → Represents.rep s a4 x_a4 →
      body_eo__24seq_5feval_5freplace_5fall_5frec s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 le_rfl hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 a3 a4 s x_a0 x_a1 x_a2 x_a3 x_a4 hk hinv hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold body_eo__24seq_5feval_5freplace_5fall_5frec body_eo__24seq_5feval_5freplace_5fall_5frec_loop
  step with step_eo__24seq_5feval_5freplace_5fall_5frec_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24seq_5feval_5freplace_5fall_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24seq_5feval_5freplace_5fall_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5feval_5freplace_5fall_5frec.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24seq_5feval_5freplace_5fall_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 979#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24seq_5feval_5freplace_5fall_5frec s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__seq_eval_replace_all_rec x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_979 hsem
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
      exact ProgramSem.to_979 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5feval_5freplace_5fall_5frec_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24seq_5ffind_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5ffind s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_find.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_find.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5ffind
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__seq_find.case_0
  case_done hinv hG with h_a2 in EoCases.__seq_find.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24seq_5ffind_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5ffind s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_find.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_find.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5ffind
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__seq_find.case_1
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__seq_find.case_1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Seq.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 dropping h_a0 h_v1 h_v4 he_v5 e_v5 v1 v4
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__seq_find.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s1 1#u32 (-1) (by scalar_tac) hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv1 s1 v3 v5
  case_done hinv2 hG with h_v6 in EoCases.__seq_find.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v3 hn_v4

theorem case_2_eo__24seq_5ffind_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5ffind s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_find.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_find.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5ffind
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_find.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_find.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_find.case_2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_a2 h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24seq_5fis_5fprefix s4 a1 v9 _ _ hinv4 h64 (hG.rem hrem) h_a1 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v9 hinv4 s4 v9
  have h_ite_v14 := (show if_0_eo__24seq_5ffind s5 v10 a2 v2 a1 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24seq_5ffind
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_11 h_a2)
    · ite_branch hbv_11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by scalar_tac) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v10 v10
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_a2 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_v2 dropping h_a2 h_v11 he_v12 e_v12 v11
      store_step with ih.eo__24seq_5ffind s7 v2 a1 v12 _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_a1 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_a1 h_v12 h_v2 hinv7 s7 v12 v2
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_11 h_v13)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v14 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_a1 h_ite_v14 h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v14 in EoCases.__seq_find.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's fall-through helpers of `__seq_find`, each the program's cases from its first on. -/
theorem eo__24seq_5ffind.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___seq_find x_a0 x_a1 x_a2 =
      firstSome [EoCases.__seq_find.case_1 x_a0 x_a1 x_a2, EoCases.__seq_find.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___seq_find
  unfold EoCases.__seq_find.case_1 EoCases.__seq_find.case_2
  logos_eq_deep

/-- logos's `__seq_find` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5ffind.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __seq_find x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_find.case_0 x_a0 x_a1 x_a2, EoCases.__seq_find.case_1 x_a0 x_a1 x_a2, EoCases.__seq_find.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __seq_find
  unfold EoCases.__seq_find.case_0
  have hn := eo__24seq_5ffind.helper_1
  logos_eq_deep

theorem body_eo__24seq_5ffind_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24seq_5ffind s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_find x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5ffind.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24seq_5ffind
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24seq_5ffind_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24seq_5ffind_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24seq_5ffind_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__seq_find.case_0 EoCases.__seq_find.case_1 EoCases.__seq_find.case_2

theorem eo__24seq_5ffind_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5ffind.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24seq_5ffind
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 980#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24seq_5ffind s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__seq_find x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_980 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_980 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5ffind_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24seq_5fis_5fnon_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5fis_5fnon_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_is_non_empty.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_is_non_empty.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5fis_5fnon_5fempty
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_is_non_empty.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_is_non_empty.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 he_v6 e_v6 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_is_non_empty.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__seq_is_non_empty.case_0
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v8 dropping h_v4 h_v5 h_v6 h_v9 he_v10 hinv1 e_v10 s1 v4 v5 v6 v9
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__seq_is_non_empty.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying dropping h_v10 h_v8 hinv2 s2 v10 v8
  case_done hinv3 hG with h_v11 in EoCases.__seq_is_non_empty.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

theorem case_1_eo__24seq_5fis_5fnon_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5fis_5fnon_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_is_non_empty.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_is_non_empty.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5fis_5fnon_5fempty
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_is_non_empty.case_1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 he_v3 e_v3 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__seq_is_non_empty.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__seq_is_non_empty.case_1 using hn_a0 hn_v1 hn_v2

theorem case_2_eo__24seq_5fis_5fnon_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5fis_5fnon_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__seq_is_non_empty.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__seq_is_non_empty.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5fis_5fnon_5fempty
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__seq_is_non_empty.case_2 using hn_a0

/-- logos's `__seq_is_non_empty` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5fis_5fnon_5fempty.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __seq_is_non_empty x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_is_non_empty.case_0 x_a0, EoCases.__seq_is_non_empty.case_1 x_a0, EoCases.__seq_is_non_empty.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __seq_is_non_empty
  unfold EoCases.__seq_is_non_empty.case_0 EoCases.__seq_is_non_empty.case_1 EoCases.__seq_is_non_empty.case_2
  logos_eq

theorem body_eo__24seq_5fis_5fnon_5fempty_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24seq_5fis_5fnon_5fempty s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_is_non_empty x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5fis_5fnon_5fempty.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24seq_5fis_5fnon_5fempty
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24seq_5fis_5fnon_5fempty_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24seq_5fis_5fnon_5fempty_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with case_2_eo__24seq_5fis_5fnon_5fempty_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hc0 hc1 hc2 in EoCases.__seq_is_non_empty.case_0 EoCases.__seq_is_non_empty.case_1 EoCases.__seq_is_non_empty.case_2

theorem eo__24seq_5fis_5fnon_5fempty_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5fis_5fnon_5fempty.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24seq_5fis_5fnon_5fempty
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24seq_5fis_5fnon_5fempty s1 a0) (fun s' t => Represents.rep s' t (__seq_is_non_empty x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5fis_5fnon_5fempty_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_is_prefix.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__seq_is_prefix.case_0 x_a0 x_a1 = some (__seq_is_prefix y0 y1)
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__seq_is_prefix.case_0
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  case_done hinv1 hG with h_v0 in EoCases.__seq_is_prefix.case_0 using hn_a0 hn_a1

theorem case_1_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_is_prefix.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__seq_is_prefix.case_1 x_a0 x_a1 = some (__seq_is_prefix y0 y1)
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_1
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_1
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 he_v13 hinv1 e_v13 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_1
  pat_same v12 v5 with h_v12 h_v5 using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_1
  case_again hinv2 hG with h_v2 h_v9 in EoCases.__seq_is_prefix.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

theorem case_2_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_is_prefix.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__seq_is_prefix.case_2 x_a0 x_a1 = some (__seq_is_prefix y0 y1)
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_2
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v1 h_v2 he_v6 e_v6 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_2
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_2
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_v8 h_v9 dropping h_v4 h_v5 h_v6 he_v10 hinv1 e_v10 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_2
  pat_unapply h_a1 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_2
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_2
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v9 h_v15 h_v16 dropping h_a1 h_v10 h_v12 h_v13 h_v8 he_v17 hinv2 e_v17 s2 v10 v12 v13 v8
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__seq_is_prefix.case_2
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv3 else hinv3 hG in EoCases.__seq_is_prefix.case_2
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s3 e_v21 (by rw [he_v21]; exact empty_args) hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v9 h_v19 h_v20 dropping h_v15 h_v16 h_v17 he_v21 hinv3 e_v21 s3 v15 v16 v17
  pat_same v19 v21 with h_v19 h_v21 using hinv4 else hinv4 hG in EoCases.__seq_is_prefix.case_2
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_eq s4 e_v22 (by rw [he_v22]; rfl) h_v9 h_v20 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v9 h_v20 dropping h_v19 h_v21 he_v22 hinv4 e_v22 s4 v19 v21
  have h_ite_v26 := (show if_0_eo__24seq_5fis_5fprefix s5 v22 v9 v20 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24seq_5fis_5fprefix
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
    · ite_branch hbv_23
      store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v9 h_v20 dropping h_v22 v22
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_23 h_v23)
    · ite_branch hbv_23
      store_step with ih.eo__24eo_5ftypeof s5 v9 _ hinv5 h64 (hG.rem hrem) h_v9 as ⟨v24, s6, hinv6, h_v24⟩ growing hG carrying h_v9 h_v20 dropping h_v22 v22
      store_step with ih.eo__24are_5fdistinct_5fterms_5ftype s6 v9 v20 v24 _ _ _ hinv6 h64 (hG.rem hrem) h_v9 h_v20 h_v24 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying dropping h_v20 h_v24 h_v9 v20 v24 v9
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_23 h_v25)
    · ite_branch hbv_23
      ite_stuck hinv5 hG with hx_23)
  store_step with h_ite_v26 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying dropping h_ite_v26 h_v20 h_v22 h_v9 hinv5 s5 v20 v22 v9
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v26 dropping hinv6 s6
  have h_req_v29 := (show requires_1_eo__24seq_5fis_5fprefix s7 v26 v27 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24seq_5fis_5fprefix
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v26 v27 with h_v26 h_v27 using hinv7 hG
    req_stuck h_v26 as hq_v26 using hinv7 hG
    store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v26 h_v27 hinv7 s7 v26 v27
    req_done hinv8 hG with h_v28 using hq_v26)
  store_step with h_req_v29 as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying dropping h_req_v29 h_v26 h_v27 hinv7 s7 v26 v27
  case_done hinv9 hG with h_v29 in EoCases.__seq_is_prefix.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v12 hn_v13 hn_v15 hn_v16 hn_v19 hn_v20

theorem case_3_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_is_prefix.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__seq_is_prefix.case_3 x_a0 x_a1 = some (__seq_is_prefix y0 y1)
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__seq_is_prefix.case_3
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Seq.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 dropping h_a0 h_v1 h_v4 he_v5 e_v5 v1 v4
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_3
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv1 s1 v3 v5
  case_done hinv2 hG with h_v6 in EoCases.__seq_is_prefix.case_3 using hn_a0 hn_a1 hn_v1 hn_v3 hn_v4

theorem case_4_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_is_prefix.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__seq_is_prefix.case_4 x_a0 x_a1 = some (__seq_is_prefix y0 y1)
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_is_prefix.case_4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v4 h_v5 dropping h_a0 h_v1 h_v2 he_v6 e_v6 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_4
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__seq_is_prefix.case_4
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_v8 dropping h_v4 h_v5 h_v6 h_v9 he_v10 hinv1 e_v10 s1 v4 v5 v6 v9
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_4
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a1 as ⟨v12, x_v12, h_v12⟩ else hinv2 hG in EoCases.__seq_is_prefix.case_4
  obtain hn_v12 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv2 h_a1
  pat_unapply h_v12 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__seq_is_prefix.case_4
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_Seq.construct s2 e_v16 (by rw [he_v16]; exact empty_args) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_v14 dropping h_a1 h_v10 h_v12 h_v15 h_v8 he_v16 hinv2 e_v16 s2 v10 v12 v15 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv3 else hinv3 hG in EoCases.__seq_is_prefix.case_4
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying dropping h_v14 h_v16 hinv3 s3 v14 v16
  case_done hinv4 hG with h_v17 in EoCases.__seq_is_prefix.case_4 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v12 hn_v14 hn_v15

theorem cases_0_0_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          ∀ d, firstSome [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] d = __seq_is_prefix y0 y1
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_0 x_a0 x_a1 = none ∧ EoCases.__seq_is_prefix.case_1 x_a0 x_a1 = none ∧ EoCases.__seq_is_prefix.case_2 x_a0 x_a1 = none ∧ EoCases.__seq_is_prefix.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  group_round_step with case_0_eo__24seq_5fis_5fprefix_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] = [] ++ [EoCases.__seq_is_prefix.case_0 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1
  group_round_step with case_1_eo__24seq_5fis_5fprefix_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] = [EoCases.__seq_is_prefix.case_0 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_1 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hl_0
  group_round_step with case_2_eo__24seq_5fis_5fprefix_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] = [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_2 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_3 x_a0 x_a1] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hl_0 hl_1
  group_round_step with case_3_eo__24seq_5fis_5fprefix_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] = [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_3 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          ∀ d, firstSome [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] d = __seq_is_prefix y0 y1
      | core.result.Result.Ok none => EoCases.__seq_is_prefix.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  group_round_step with case_4_eo__24seq_5fis_5fprefix_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] = [] ++ [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1
  group_none hinv1 hG with hl_4

/-- logos's fall-through helpers of `__seq_is_prefix`, each the program's cases from its first on. -/
theorem eo__24seq_5fis_5fprefix.helper_2 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___seq_is_prefix x_a0 x_a1 =
      firstSome [EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1, EoCases.__seq_is_prefix.case_4 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_2___seq_is_prefix
  unfold EoCases.__seq_is_prefix.case_2 EoCases.__seq_is_prefix.case_3 EoCases.__seq_is_prefix.case_4
  logos_eq_deep

theorem eo__24seq_5fis_5fprefix.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___seq_is_prefix x_a0 x_a1 =
      firstSome [EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1, EoCases.__seq_is_prefix.case_4 x_a0 x_a1] HasStuck.stuck := by
  have hn := eo__24seq_5fis_5fprefix.helper_2
  conv => lhs; unfold Eo.__eo_l_1___seq_is_prefix
  unfold EoCases.__seq_is_prefix.case_1
  logos_eq_deep

/-- logos's `__seq_is_prefix` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5fis_5fprefix.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __seq_is_prefix x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1, EoCases.__seq_is_prefix.case_4 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __seq_is_prefix
  unfold EoCases.__seq_is_prefix.case_0
  have hn := eo__24seq_5fis_5fprefix.helper_1
  logos_eq_deep

theorem step_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__seq_is_prefix x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __seq_is_prefix x_a0 x_a1 = __seq_is_prefix y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5fis_5fprefix.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24seq_5fis_5fprefix
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  body_group_round_step with cases_0_0_eo__24seq_5fis_5fprefix_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 hbud
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1, EoCases.__seq_is_prefix.case_4 x_a0 x_a1] = [] ++ [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0 hn_a1
  body_group_round_step with cases_0_1_eo__24seq_5fis_5fprefix_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 hbud
    split (show [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1, EoCases.__seq_is_prefix.case_4 x_a0 x_a1] = [EoCases.__seq_is_prefix.case_0 x_a0 x_a1, EoCases.__seq_is_prefix.case_1 x_a0 x_a1, EoCases.__seq_is_prefix.case_2 x_a0 x_a1, EoCases.__seq_is_prefix.case_3 x_a0 x_a1] ++ [EoCases.__seq_is_prefix.case_4 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3
  round_stuck hinv3 hG using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 in EoCases.__seq_is_prefix.case_0 EoCases.__seq_is_prefix.case_1 EoCases.__seq_is_prefix.case_2 EoCases.__seq_is_prefix.case_3 EoCases.__seq_is_prefix.case_4

theorem body_eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_is_prefix x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24seq_5fis_5fprefix s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_is_prefix x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24seq_5fis_5fprefix body_eo__24seq_5fis_5fprefix_loop
  step with step_eo__24seq_5fis_5fprefix_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24seq_5fis_5fprefix at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24seq_5fis_5fprefix_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5fis_5fprefix.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24seq_5fis_5fprefix
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 982#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24seq_5fis_5fprefix s1 a0 a1) (fun s' t => Represents.rep s' t (__seq_is_prefix x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_982 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_982 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5fis_5fprefix_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_subsequence_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__seq_subsequence_rec.case_0 x_a0 x_a1 x_a2 = some (__seq_subsequence_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__seq_subsequence_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24seq_5fsubsequence_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_seq_2eempty.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__seq_subsequence_rec.case_0
  obtain hn_v1 := CtorSpec.eo_seq_2eempty.fields_ne_stuck hinv h_a2
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__seq_subsequence_rec.case_0
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Seq.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 h_v4 dropping h_a2 h_v1 he_v5 e_v5 v1
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_Seq.construct s1 e_v6 (by rw [he_v6]; exact empty_args) hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 dropping h_v3 h_v5 he_v6 hinv1 e_v6 s1 v3 v5
  store_step with Store.apply_rep s2 v6 v4 _ _ hinv2 h64 h_v6 h_v4 (by ns_tac) (by ns_tac) as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv2 s2 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_seq_2eempty.construct s3 e_v8 (by rw [he_v8]; rfl) h_v7 hinv3 h64 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_v7 he_v8 hinv3 e_v8 s3 v7
  case_done hinv4 hG with h_v8 in EoCases.__seq_subsequence_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v3 hn_v4

theorem case_1_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_subsequence_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__seq_subsequence_rec.case_1 x_a0 x_a1 x_a2 = some (__seq_subsequence_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__seq_subsequence_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24seq_5fsubsequence_5frec
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s 0#u32 (0) (by scalar_tac) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_1
  store_step with ih.eo__24eo_5ftypeof s1 a2 _ hinv1 h64 (hG.rem hrem) h_a2 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo_seq_2eempty.construct s2 e_v2 (by rw [he_v2]; rfl) h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__seq_subsequence_rec.case_1 using hn_a0 hn_a1 hn_a2

theorem case_2_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_subsequence_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__seq_subsequence_rec.case_2 x_a0 x_a1 x_a2 = some (__seq_subsequence_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__seq_subsequence_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24seq_5fsubsequence_5frec
  have hG := Store.Grows.refl s
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s 0#u32 (0) (by scalar_tac) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_2
  pat_unapply h_a2 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_2
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v3 h_v5 h_v6 dropping h_a0 h_a2 h_v0 h_v2 he_v7 hinv1 e_v7 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__seq_subsequence_rec.case_2
  pat_unapply h_v6 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__seq_subsequence_rec.case_2
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_v3 h_v9 h_v10 dropping h_v5 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v5 v6 v7
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__seq_subsequence_rec.case_2
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s3 e_v12 (by rw [he_v12]; exact empty_args) hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_v3 h_v10 dropping h_v11 h_v9 he_v12 hinv3 e_v12 s3 v11 v9
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s4 e_v13 (by rw [he_v13]; exact empty_args) hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_v3 h_v10 h_v12 dropping he_v13 hinv4 e_v13 s4
  store_step with Store.apply_rep s5 v13 v10 _ _ hinv5 h64 h_v13 h_v10 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a1 h_v3 h_v12 dropping h_v10 h_v13 hinv5 s5 v10 v13
  store_step with Store.apply_rep s6 v12 v14 _ _ hinv6 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_a1 h_v3 dropping h_v12 h_v14 hinv6 s6 v12 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_a1 h_v3 h_v15 dropping hinv7 s7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s8 1#u32 (-1) (by scalar_tac) hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_a1 h_v3 h_v15 h_v16 dropping hinv8 s8
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_add s9 e_v18 (by rw [he_v18]; rfl) h_a1 h_v17 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v3 h_v15 h_v16 dropping h_a1 h_v17 he_v18 hinv9 e_v18 s9 v17
  store_step with ih.eo__24seq_5fsubsequence_5frec s10 v16 v18 v3 _ _ _ hinv10 h64 (hG.rem hrem) h_v16 h_v18 h_v3 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v15 dropping h_v16 h_v18 h_v3 hinv10 s10 v16 v18 v3
  store_step with Store.apply_mk_rep s11 v15 v19 _ _ hinv11 h64 h_v15 h_v19 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying dropping h_v15 h_v19 hinv11 s11 v15 v19
  case_done hinv12 hG with h_v20 in EoCases.__seq_subsequence_rec.case_2 using hn_a0 hn_a1 hn_a2 hn_v2 hn_v3 hn_v5 hn_v6 hn_v9 hn_v10

theorem case_3_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__seq_subsequence_rec.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__seq_subsequence_rec.case_3 x_a0 x_a1 x_a2 = some (__seq_subsequence_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__seq_subsequence_rec.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24seq_5fsubsequence_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__seq_subsequence_rec.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__seq_subsequence_rec.case_3
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 h_v4 h_v5 dropping h_a2 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_3
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__seq_subsequence_rec.case_3
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_seq_2eunit.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 dropping h_v4 h_v5 h_v6 h_v9 he_v10 hinv1 e_v10 s1 v4 v5 v6 v9
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__seq_subsequence_rec.case_3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by scalar_tac) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_v10 h_v8 hinv2 s2 v10 v8
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s3 e_v12 (by rw [he_v12]; rfl) h_a0 h_v11 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v11 he_v12 hinv3 e_v12 s3 v11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by scalar_tac) hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_v2 h_v12 dropping hinv4 s4
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_add s5 e_v14 (by rw [he_v14]; rfl) h_a1 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v12 dropping h_a1 h_v13 he_v14 hinv5 e_v14 s5 v13
  case_again hinv6 hG with h_v12 h_v14 h_v2 in EoCases.__seq_subsequence_rec.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

/-- logos's `__seq_subsequence_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24seq_5fsubsequence_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __seq_subsequence_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__seq_subsequence_rec.case_0 x_a0 x_a1 x_a2, EoCases.__seq_subsequence_rec.case_1 x_a0 x_a1 x_a2, EoCases.__seq_subsequence_rec.case_2 x_a0 x_a1 x_a2, EoCases.__seq_subsequence_rec.case_3 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __seq_subsequence_rec
  unfold EoCases.__seq_subsequence_rec.case_0 EoCases.__seq_subsequence_rec.case_1 EoCases.__seq_subsequence_rec.case_2 EoCases.__seq_subsequence_rec.case_3
  logos_eq

theorem step_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__seq_subsequence_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __seq_subsequence_rec x_a0 x_a1 x_a2 = __seq_subsequence_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24seq_5fsubsequence_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24seq_5fsubsequence_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv1 hG
  round_step with case_0_eo__24seq_5fsubsequence_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2
  round_step with case_1_eo__24seq_5fsubsequence_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0
  round_step with case_2_eo__24seq_5fsubsequence_5frec_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0 hc1
  round_step with case_3_eo__24seq_5fsubsequence_5frec_spec n ih s4 a0 a1 a2 x_a0 x_a1 x_a2 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2
  round_stuck hinv5 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3 in EoCases.__seq_subsequence_rec.case_0 EoCases.__seq_subsequence_rec.case_1 EoCases.__seq_subsequence_rec.case_2 EoCases.__seq_subsequence_rec.case_3

theorem body_eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_subsequence_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24seq_5fsubsequence_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__seq_subsequence_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24seq_5fsubsequence_5frec body_eo__24seq_5fsubsequence_5frec_loop
  step with step_eo__24seq_5fsubsequence_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24seq_5fsubsequence_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24seq_5fsubsequence_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24seq_5fsubsequence_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24seq_5fsubsequence_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 983#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24seq_5fsubsequence_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__seq_subsequence_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_983 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_983 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24seq_5fsubsequence_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_set_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__set_is_not_subset.case_0
  obtain hn_v1 := CtorSpec.eo_set_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_0
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Set.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 dropping h_a0 h_v1 h_v4 he_v5 e_v5 v1 v4
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_0
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv1 s1 v3 v5
  case_done hinv2 hG with h_v6 in EoCases.__set_is_not_subset.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v3 hn_v4

theorem case_1_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 dropping h_a0 h_v2 he_v3 e_v3 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_1
  pat_destruct CtorSpec.eo_set_2eempty.destruct h_a1 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__set_is_not_subset.case_1
  obtain hn_v5 := CtorSpec.eo_set_2eempty.fields_ne_stuck hinv1 h_a1
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_1
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_Set.construct s1 e_v9 (by rw [he_v9]; exact empty_args) hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v7 dropping h_a1 h_v1 h_v3 h_v5 h_v8 he_v9 hinv1 e_v9 s1 v1 v3 v5 v8
  pat_same v7 v9 with h_v7 h_v9 using hinv2 else hinv2 hG in EoCases.__set_is_not_subset.case_1
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying dropping h_v7 h_v9 hinv2 s2 v7 v9
  case_done hinv3 hG with h_v10 in EoCases.__set_is_not_subset.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v5 hn_v7 hn_v8

theorem case_2_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_2
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_2
  pat_unapply h_a1 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a2 h_v2 h_v5 h_v6 dropping h_a1 h_v1 h_v3 he_v7 hinv1 e_v7 s1 v1 v3
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__set_is_not_subset.case_2
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s2 e_v8 (by rw [he_v8]; rfl) h_v2 h_v6 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a2 h_v2 h_v6 dropping h_v5 h_v7 he_v8 hinv2 e_v8 s2 v5 v7
  have h_ite_v11 := (show if_0_eo__24set_5fis_5fnot_5fsubset s3 v8 v2 v6 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24set_5fis_5fnot_5fsubset
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a2 h_v2 h_v6 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24are_5fdistinct_5fterms_5ftype s3 v2 v6 a2 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v6 h_a2 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying dropping h_a2 h_v2 h_v6 h_v8 v2 v6 v8
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_9 h_v10)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v11 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v2 h_v6 h_v8 hinv3 s3 v2 v6 v8
  case_done hinv4 hG with h_v11 in EoCases.__set_is_not_subset.case_2 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v5 hn_v6

theorem case_3_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_3
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_3
  pat_unapply h_a1 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_3
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_3
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_set_2eunion.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a2 h_v2 h_v6 h_v8 h_v9 dropping h_a1 h_v1 h_v3 h_v5 he_v10 hinv1 e_v10 s1 v1 v3 v5
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__set_is_not_subset.case_3
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__set_is_not_subset.case_3
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a2 h_v2 h_v6 h_v12 h_v13 dropping h_v10 h_v8 h_v9 he_v14 hinv2 e_v14 s2 v10 v8 v9
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__set_is_not_subset.case_3
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_eq s3 e_v15 (by rw [he_v15]; rfl) h_v2 h_v13 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a2 h_v2 h_v6 h_v13 dropping h_v12 h_v14 he_v15 hinv3 e_v15 s3 v12 v14
  have h_ite_v18 := (show if_1_eo__24set_5fis_5fnot_5fsubset s4 v15 v2 v13 a2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24set_5fis_5fnot_5fsubset
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      store_step with Store.literal_boolean_spec s4 false hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a2 h_v2 h_v6 h_v13 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      store_step with ih.eo__24are_5fdistinct_5fterms_5ftype s4 v2 v13 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_v2 h_v13 h_a2 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_a2 h_v2 h_v6 dropping h_v13 h_v15 v13 v15
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_16 h_v17)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v18 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a2 h_v2 h_v6 dropping h_ite_v18 h_v13 h_v15 hinv4 s4 v13 v15
  have h_ite_v23 := (show if_2_eo__24set_5fis_5fnot_5fsubset s5 v18 v2 v6 a2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24set_5fis_5fnot_5fsubset
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
    · ite_branch hbv_19
      step as ⟨e_v19, he_v19⟩
      store_step with CtorSpec.eo_set_2esingleton.construct s5 e_v19 (by rw [he_v19]; exact empty_args) hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a2 h_v2 h_v6 dropping h_v18 he_v19 e_v19 v18
      store_step with Store.apply_rep s6 v19 v2 _ _ hinv6 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a2 h_v6 dropping h_v19 h_v2 v19 v2
      store_step with ih.eo__24set_5fis_5fnot_5fsubset s7 v20 v6 a2 _ _ _ hinv7 h64 (hG.rem hrem) h_v20 h_v6 h_a2 as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying dropping h_a2 h_v20 h_v6 hinv7 s7 v20 v6
      ite_done hinv8 hG with (eo_ite_true_rep _ hx_19 h_v21)
    · ite_branch hbv_19
      store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying dropping h_v18 h_v2 h_v6 v18 v2 v6
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_19 h_v22)
    · ite_branch hbv_19
      ite_stuck hinv5 hG with hx_19)
  store_step with h_ite_v23 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_ite_v23 h_v18 h_v2 h_v6 hinv5 s5 v18 v2 v6
  case_done hinv6 hG with h_v23 in EoCases.__set_is_not_subset.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v5 hn_v6 hn_v8 hn_v9 hn_v12 hn_v13

theorem case_4_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_4_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__set_is_not_subset.case_4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_set_2eunion.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_a2 h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_4
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__set_is_not_subset.case_4
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a1 h_a2 h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 he_v10 hinv1 e_v10 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__set_is_not_subset.case_4
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a1 h_a2 h_v2 h_v9 dropping h_v10 h_v8 he_v11 hinv2 e_v11 s2 v10 v8
  store_step with Store.apply_rep s3 v11 v9 _ _ hinv3 h64 h_v11 h_v9 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v11 h_v9 hinv3 s3 v11 v9
  store_step with ih.eo__24set_5fis_5fnot_5fsubset s4 v12 a1 a2 _ _ _ hinv4 h64 (hG.rem hrem) h_v12 h_a1 h_a2 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v12 hinv4 s4 v12
  have h_ite_v16 := (show if_4_eo__24set_5fis_5fnot_5fsubset s5 v13 v2 a1 a2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24set_5fis_5fnot_5fsubset
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v13 with ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩
    · ite_branch hbv_14
      store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v13 v13
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_14 h_v14)
    · ite_branch hbv_14
      store_step with ih.eo__24set_5fis_5fnot_5fsubset s5 v2 a1 a2 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_a1 h_a2 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_a1 h_a2 h_v13 h_v2 v13 v2
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_14 h_v15)
    · ite_branch hbv_14
      ite_stuck hinv5 hG with hx_14)
  store_step with h_ite_v16 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying dropping h_a1 h_a2 h_ite_v16 h_v13 h_v2 hinv5 s5 v13 v2
  case_done hinv6 hG with h_v16 in EoCases.__set_is_not_subset.case_4 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

theorem cases_0_0_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2 = none ∧ EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2 = none ∧ EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2 = none ∧ EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24set_5fis_5fnot_5fsubset_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] = [] ++ [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1 hn_a2
  group_step with case_1_eo__24set_5fis_5fnot_5fsubset_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] = [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hn_a2 hl_0
  group_step with case_2_eo__24set_5fis_5fnot_5fsubset_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] = [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1
  group_step with case_3_eo__24set_5fis_5fnot_5fsubset_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] = [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24set_5fis_5fnot_5fsubset_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] = [] ++ [EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hn_a2
  group_none hinv1 hG with hl_4

/-- logos's `__set_is_not_subset` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24set_5fis_5fnot_5fsubset.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __set_is_not_subset x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __set_is_not_subset
  unfold EoCases.__set_is_not_subset.case_0 EoCases.__set_is_not_subset.case_1 EoCases.__set_is_not_subset.case_2 EoCases.__set_is_not_subset.case_3 EoCases.__set_is_not_subset.case_4
  logos_eq

theorem body_eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24set_5fis_5fnot_5fsubset s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__set_is_not_subset x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24set_5fis_5fnot_5fsubset.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24set_5fis_5fnot_5fsubset
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  body_group_step with cases_0_0_eo__24set_5fis_5fnot_5fsubset_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] = [] ++ [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0 hn_a1 hn_a2
  body_group_step with cases_0_1_eo__24set_5fis_5fnot_5fsubset_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2
    split (show [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] = [EoCases.__set_is_not_subset.case_0 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_1 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_2 x_a0 x_a1 x_a2, EoCases.__set_is_not_subset.case_3 x_a0 x_a1 x_a2] ++ [EoCases.__set_is_not_subset.case_4 x_a0 x_a1 x_a2] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3
  body_stuck hinv2 hG using hn_a0 hn_a1 hn_a2 hl_0 hl_1 hl_2 hl_3 hl_4 in EoCases.__set_is_not_subset.case_0 EoCases.__set_is_not_subset.case_1 EoCases.__set_is_not_subset.case_2 EoCases.__set_is_not_subset.case_3 EoCases.__set_is_not_subset.case_4

theorem eo__24set_5fis_5fnot_5fsubset_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24set_5fis_5fnot_5fsubset.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24set_5fis_5fnot_5fsubset
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 984#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24set_5fis_5fnot_5fsubset s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__set_is_not_subset x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_984 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_984 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24set_5fis_5fnot_5fsubset_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24set_5funion_5fto_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24set_5funion_5fto_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_union_to_list.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_union_to_list.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24set_5funion_5fto_5flist
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_union_to_list.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__set_union_to_list.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo_set_2eunion.construct s e_v6 (by rw [he_v6]; exact empty_args) hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__set_union_to_list.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__set_union_to_list.case_0
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 he_v10 hinv1 e_v10 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__set_union_to_list.case_0
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__40_40TypedList_2econs.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v8 he_v11 hinv2 e_v11 s2 v10 v8
  store_step with Store.apply_rep s3 v11 v9 _ _ hinv3 h64 h_v11 h_v9 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 dropping h_v11 h_v9 hinv3 s3 v11 v9
  store_step with ih.eo__24set_5funion_5fto_5flist s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v12 dropping h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v12 v13 _ _ hinv5 h64 h_v12 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv5 s5 v12 v13
  case_done hinv6 hG with h_v14 in EoCases.__set_union_to_list.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

theorem case_1_eo__24set_5funion_5fto_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24set_5funion_5fto_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_union_to_list.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_union_to_list.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24set_5funion_5fto_5flist
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_set_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__set_union_to_list.case_1
  obtain hn_v1 := CtorSpec.eo_set_2eempty.fields_ne_stuck hinv h_a0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__set_union_to_list.case_1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_Set.construct s e_v5 (by rw [he_v5]; exact empty_args) hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v3 h_v4 dropping h_a0 h_v1 he_v5 e_v5 v1
  pat_same v3 v5 with h_v3 h_v5 using hinv1 else hinv1 hG in EoCases.__set_union_to_list.case_1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40_40TypedList_2enil.construct s1 e_v6 (by rw [he_v6]; exact empty_args) hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 dropping h_v3 h_v5 he_v6 hinv1 e_v6 s1 v3 v5
  store_step with Store.apply_rep s2 v6 v4 _ _ hinv2 h64 h_v6 h_v4 (by ns_tac) (by ns_tac) as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv2 s2 v4 v6
  case_done hinv3 hG with h_v7 in EoCases.__set_union_to_list.case_1 using hn_a0 hn_v1 hn_v3 hn_v4

theorem case_2_eo__24set_5funion_5fto_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24set_5funion_5fto_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__set_union_to_list.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__set_union_to_list.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24set_5funion_5fto_5flist
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__set_union_to_list.case_2
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_set_2esingleton.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__set_union_to_list.case_2
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__40_40TypedList_2econs.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 hinv2 s2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__40_40TypedList_2econs.construct s3 e_v6 (by rw [he_v6]; exact empty_args) hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v5 dropping he_v6 hinv3 e_v6 s3
  store_step with ih.eo__24eo_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v5 h_v6 dropping h_v2 hinv4 s4 v2
  store_step with ih.eo__24eo_5fnil s5 v6 v7 _ _ hinv5 h64 (hG.rem hrem) h_v6 h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v5 dropping h_v6 h_v7 hinv5 s5 v6 v7
  store_step with Store.apply_mk_rep s6 v5 v8 _ _ hinv6 h64 h_v5 h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v5 h_v8 hinv6 s6 v5 v8
  case_done hinv7 hG with h_v9 in EoCases.__set_union_to_list.case_2 using hn_a0 hn_v1 hn_v2

/-- logos's `__set_union_to_list` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24set_5funion_5fto_5flist.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __set_union_to_list x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__set_union_to_list.case_0 x_a0, EoCases.__set_union_to_list.case_1 x_a0, EoCases.__set_union_to_list.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __set_union_to_list
  unfold EoCases.__set_union_to_list.case_0 EoCases.__set_union_to_list.case_1 EoCases.__set_union_to_list.case_2
  logos_eq

theorem body_eo__24set_5funion_5fto_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24set_5funion_5fto_5flist s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__set_union_to_list x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24set_5funion_5fto_5flist.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24set_5funion_5fto_5flist
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24set_5funion_5fto_5flist_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24set_5funion_5fto_5flist_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with case_2_eo__24set_5funion_5fto_5flist_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hc0 hc1 hc2 in EoCases.__set_union_to_list.case_0 EoCases.__set_union_to_list.case_1 EoCases.__set_union_to_list.case_2

theorem eo__24set_5funion_5fto_5flist_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24set_5funion_5fto_5flist.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24set_5funion_5fto_5flist
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 985#u32 _ [a0] rfl
    (fun s1 => body_eo__24set_5funion_5fto_5flist s1 a0) (fun s' t => Represents.rep s' t (__set_union_to_list x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_985 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_985 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24set_5funion_5fto_5flist_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdd_5fhas_5fdt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdd_5fhas_5fdt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dd_has_dt.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dd_has_dt.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdd_5fhas_5fdt
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdd_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_dd_has_dt.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_streq s e_v4 (by rw [he_v4]; rfl) h_a0 h_v1 hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_a0 h_v3 dropping h_a1 h_v1 h_v2 he_v4 e_v4 v1 v2
  rw [← Bridge.native_streq] at h_v4
  store_step with ih.eo__24smtx_5fdd_5fhas_5fdt s1 a0 v3 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v3 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v4 dropping h_a0 h_v3 hinv1 s1 v3
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_or s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  rw [← Bridge.native_or] at h_v6
  case_done hinv3 hG with h_v6 in EoCases.__smtx_dd_has_dt.case_0 using

theorem case_1_eo__24smtx_5fdd_5fhas_5fdt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdd_5fhas_5fdt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dd_has_dt.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dd_has_dt.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdd_5fhas_5fdt
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdd_2enil.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dd_has_dt.case_1
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dd_has_dt.case_1 using

/-- logos's `__smtx_dd_has_dt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdd_5fhas_5fdt.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dd_has_dt x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dd_has_dt.case_0 x_a0 x_a1, EoCases.__smtx_dd_has_dt.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_dd_has_dt
  unfold EoCases.__smtx_dd_has_dt.case_0 EoCases.__smtx_dd_has_dt.case_1
  logos_eq

theorem body_eo__24smtx_5fdd_5fhas_5fdt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdd_5fhas_5fdt s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dd_has_dt x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdd_5fhas_5fdt.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdd_5fhas_5fdt
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdd_5fhas_5fdt_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdd_5fhas_5fdt_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dd_has_dt.case_0 EoCases.__smtx_dd_has_dt.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdd_5fhas_5fdt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdd_5fhas_5fdt.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdd_5fhas_5fdt
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 986#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdd_5fhas_5fdt s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dd_has_dt x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_986 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_986 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdd_5fhas_5fdt_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdd_5flookup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdd_5flookup s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dd_lookup.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dd_lookup.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdd_5flookup
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdd_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_dd_lookup.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_streq s e_v4 (by rw [he_v4]; rfl) h_a0 h_v1 hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_a0 h_v2 h_v3 dropping h_a1 h_v1 he_v4 e_v4 v1
  rw [← Bridge.native_streq] at h_v4
  have h_ite_v6 := (show if_0_eo__24smtx_5fdd_5flookup s1 v4 v2 a0 v3 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24smtx_5fdd_5flookup
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      ite_done hinv1 hG with (native_ite_true_rep _ hx_5 h_v2)
    · ite_branch hbv_5
      store_step with ih.eo__24smtx_5fdd_5flookup s1 a0 v3 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v3 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying dropping h_a0 h_v2 h_v3 h_v4 hinv1 s1 v2 v3 v4
      ite_done hinv2 hG with (native_ite_false_rep _ hx_5 h_v5))
  store_step with h_ite_v6 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_a0 h_ite_v6 h_v2 h_v3 h_v4 hinv1 s1 v2 v3 v4
  case_done hinv2 hG with h_v6 in EoCases.__smtx_dd_lookup.case_0 using

theorem case_1_eo__24smtx_5fdd_5flookup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdd_5flookup s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dd_lookup.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dd_lookup.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdd_5flookup
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdd_2enil.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dd_lookup.case_1
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s1 e_v1 (by rw [he_v1]; exact empty_args) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 he_v1 hinv1 e_v1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dd_lookup.case_1 using

/-- logos's `__smtx_dd_lookup` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdd_5flookup.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dd_lookup x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dd_lookup.case_0 x_a0 x_a1, EoCases.__smtx_dd_lookup.case_1 x_a0 x_a1] default) := by
  conv => lhs; unfold __smtx_dd_lookup
  unfold EoCases.__smtx_dd_lookup.case_0 EoCases.__smtx_dd_lookup.case_1
  logos_eq

theorem body_eo__24smtx_5fdd_5flookup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdd_5flookup s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dd_lookup x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdd_5flookup.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdd_5flookup
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdd_5flookup_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdd_5flookup_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dd_lookup.case_0 EoCases.__smtx_dd_lookup.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdd_5flookup_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdd_5flookup.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdd_5flookup
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 987#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdd_5flookup s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dd_lookup x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_987 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_987 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdd_5flookup_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdecl_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdecl_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_decl_inhabited.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_decl_inhabited.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdecl_5finhabited
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdd_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_decl_inhabited.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_streq s e_v4 (by rw [he_v4]; rfl) h_a0 h_v1 hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_a0 h_v2 h_v3 dropping h_a1 h_v1 he_v4 e_v4 v1
  rw [← Bridge.native_streq] at h_v4
  have h_ite_v7 := (show if_0_eo__24smtx_5fdecl_5finhabited s1 v4 v2 v3 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24smtx_5fdecl_5finhabited
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with ih.eo__24smtx_5fdt_5finhabited s1 v2 v3 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_v3 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_a0 h_v3 dropping h_v2 h_v4 v2 v4
      ite_done hinv2 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with ih.eo__24smtx_5fdecl_5finhabited s1 a0 v3 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v3 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying dropping h_a0 h_v2 h_v3 h_v4 hinv1 s1 v2 v3 v4
      ite_done hinv2 hG with (native_ite_false_rep _ hx_5 h_v6))
  store_step with h_ite_v7 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_a0 h_ite_v7 h_v2 h_v3 h_v4 hinv1 s1 v2 v3 v4
  case_done hinv2 hG with h_v7 in EoCases.__smtx_decl_inhabited.case_0 using

theorem case_1_eo__24smtx_5fdecl_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdecl_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_decl_inhabited.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_decl_inhabited.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdecl_5finhabited
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdd_2enil.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_decl_inhabited.case_1
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_decl_inhabited.case_1 using

/-- logos's `__smtx_decl_inhabited` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdecl_5finhabited.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_decl_inhabited x_a0 x_a1 =
      (firstSome [EoCases.__smtx_decl_inhabited.case_0 x_a0 x_a1, EoCases.__smtx_decl_inhabited.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_decl_inhabited
  unfold EoCases.__smtx_decl_inhabited.case_0 EoCases.__smtx_decl_inhabited.case_1
  logos_eq

theorem body_eo__24smtx_5fdecl_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdecl_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_decl_inhabited x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdecl_5finhabited.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdecl_5finhabited
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdecl_5finhabited_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdecl_5finhabited_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_decl_inhabited.case_0 EoCases.__smtx_decl_inhabited.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdecl_5finhabited_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdecl_5finhabited.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdecl_5finhabited
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 988#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdecl_5finhabited s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_decl_inhabited x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_988 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_988 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdecl_5finhabited_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdecl_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdecl_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_decl_wf_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_decl_wf_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdecl_5fwf_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdd_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_decl_wf_rec.case_0
  store_step with ih.eo__24smtx_5fdt_5fwf_5frec s a0 v2 _ _ hinv h64 hrem h_a0 h_v2 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_a0 h_v1 h_v3 dropping h_a1 h_v2 v2
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s1 e_v5 (by rw [he_v5]; rfl) h_v1 h_a0 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_a0 h_v1 h_v3 h_v4 dropping he_v5 hinv1 e_v5 s1
  store_step with ih.eo__24smtx_5finhabited_5ftype s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_a0 h_v1 h_v3 h_v4 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24smtx_5fdecl_5fwf_5frec s3 a0 v3 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v3 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v1 h_v3 h_v4 h_v6 dropping h_a0 hinv3 s3
  store_step with ih.eo__24smtx_5fdd_5fhas_5fdt s4 v1 v3 _ _ hinv4 h64 (hG.rem hrem) h_v1 h_v3 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying h_v4 h_v6 h_v7 dropping h_v1 h_v3 hinv4 s4 v1 v3
  step as ⟨e_v9, he_v9⟩
  store_step with Store.native_spec_not s5 e_v9 (by rw [he_v9]; rfl) h_v8 hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v4 h_v6 h_v7 dropping h_v8 he_v9 hinv5 e_v9 s5 v8
  rw [← Bridge.native_not] at h_v9
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s6 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v4 h_v6 dropping h_v7 h_v9 he_v10 hinv6 e_v10 s6 v7 v9
  rw [← Bridge.native_and] at h_v10
  step as ⟨e_v11, he_v11⟩
  store_step with Store.native_spec_and s7 e_v11 (by rw [he_v11]; rfl) h_v6 h_v10 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v4 dropping h_v10 h_v6 he_v11 hinv7 e_v11 s7 v10 v6
  rw [← Bridge.native_and] at h_v11
  step as ⟨e_v12, he_v12⟩
  store_step with Store.native_spec_and s8 e_v12 (by rw [he_v12]; rfl) h_v4 h_v11 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying dropping h_v11 h_v4 he_v12 hinv8 e_v12 s8 v11 v4
  rw [← Bridge.native_and] at h_v12
  case_done hinv9 hG with h_v12 in EoCases.__smtx_decl_wf_rec.case_0 using

theorem case_1_eo__24smtx_5fdecl_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdecl_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_decl_wf_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_decl_wf_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdecl_5fwf_5frec
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdd_2enil.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_decl_wf_rec.case_1
  store_step with Store.native_bool_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_decl_wf_rec.case_1 using

/-- logos's `__smtx_decl_wf_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdecl_5fwf_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_decl_wf_rec x_a0 x_a1 =
      (firstSome [EoCases.__smtx_decl_wf_rec.case_0 x_a0 x_a1, EoCases.__smtx_decl_wf_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_decl_wf_rec
  unfold EoCases.__smtx_decl_wf_rec.case_0 EoCases.__smtx_decl_wf_rec.case_1
  logos_eq

theorem body_eo__24smtx_5fdecl_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdecl_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_decl_wf_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdecl_5fwf_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdecl_5fwf_5frec
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdecl_5fwf_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdecl_5fwf_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_decl_wf_rec.case_0 EoCases.__smtx_decl_wf_rec.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdecl_5fwf_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdecl_5fwf_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdecl_5fwf_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 989#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdecl_5fwf_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_decl_wf_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_989 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_989 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdecl_5fwf_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5fcons_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5fcons_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_inhabited.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_inhabited.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5fcons_5finhabited
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_cons_inhabited.case_0
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eTypeRef.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__smtx_dt_cons_inhabited.case_0
  store_step with ih.eo__24smtx_5fdecl_5finhabited s v4 a1 _ _ hinv h64 hrem h_v4 h_a1 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24smtx_5fdt_5fcons_5finhabited s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with Store.native_spec_and s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  rw [← Bridge.native_and] at h_v7
  case_done hinv3 hG with h_v7 in EoCases.__smtx_dt_cons_inhabited.case_0 using

theorem case_1_eo__24smtx_5fdt_5fcons_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5fcons_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_inhabited.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_inhabited.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5fcons_5finhabited
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_cons_inhabited.case_1
  store_step with ih.eo__24smtx_5finhabited_5ftype s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5fdt_5fcons_5finhabited s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_and s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  rw [← Bridge.native_and] at h_v5
  case_done hinv3 hG with h_v5 in EoCases.__smtx_dt_cons_inhabited.case_1 using

theorem case_2_eo__24smtx_5fdt_5fcons_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24smtx_5fdt_5fcons_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_inhabited.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_inhabited.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5fdt_5fcons_5finhabited
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2eunit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_cons_inhabited.case_2
  store_step with Store.native_bool_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_cons_inhabited.case_2 using

/-- logos's `__smtx_dt_cons_inhabited` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5fcons_5finhabited.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_cons_inhabited x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_cons_inhabited.case_0 x_a0 x_a1, EoCases.__smtx_dt_cons_inhabited.case_1 x_a0 x_a1, EoCases.__smtx_dt_cons_inhabited.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_dt_cons_inhabited
  unfold EoCases.__smtx_dt_cons_inhabited.case_0 EoCases.__smtx_dt_cons_inhabited.case_1 EoCases.__smtx_dt_cons_inhabited.case_2
  logos_eq

theorem body_eo__24smtx_5fdt_5fcons_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5fcons_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_cons_inhabited x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5fcons_5finhabited.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdt_5fcons_5finhabited
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdt_5fcons_5finhabited_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdt_5fcons_5finhabited_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  case_step with case_2_eo__24smtx_5fdt_5fcons_5finhabited_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hc0 hc1
  body_stuck hinv3 hG using hc0 hc1 hc2 in EoCases.__smtx_dt_cons_inhabited.case_0 EoCases.__smtx_dt_cons_inhabited.case_1 EoCases.__smtx_dt_cons_inhabited.case_2 splitting x_a0 x_a1

theorem eo__24smtx_5fdt_5fcons_5finhabited_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5fcons_5finhabited.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5fcons_5finhabited
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 990#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5fcons_5finhabited s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_cons_inhabited x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_990 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_990 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5fcons_5finhabited_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5fcons_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_wf_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_wf_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5fcons_5fwf_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_cons_wf_rec.case_0
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eTypeRef.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__smtx_dt_cons_wf_rec.case_0
  store_step with ih.eo__24smtx_5fdd_5fhas_5fdt s v4 a0 _ _ hinv h64 hrem h_v4 h_a0 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_a0 h_v2 dropping h_a1 h_v1 h_v4 v1 v4
  store_step with ih.eo__24smtx_5fdt_5fcons_5fwf_5frec s1 a0 v2 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_a0 h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with Store.native_spec_and s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  rw [← Bridge.native_and] at h_v7
  case_done hinv3 hG with h_v7 in EoCases.__smtx_dt_cons_wf_rec.case_0 using

theorem case_1_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5fcons_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_wf_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_wf_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5fcons_5fwf_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_cons_wf_rec.case_1
  store_step with ih.eo__24smtx_5finhabited_5ftype s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  store_step with ih.eo__24smtx_5ftype_5fwf_5frec s1 v1 _ hinv1 h64 (hG.rem hrem) h_v1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 h_v3 dropping h_v1 hinv1 s1 v1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_and s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  rw [← Bridge.native_and] at h_v5
  store_step with ih.eo__24smtx_5fdt_5fcons_5fwf_5frec s3 a0 v2 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v5 dropping h_a0 h_v2 hinv3 s3 v2
  step as ⟨e_v7, he_v7⟩
  store_step with Store.native_spec_and s4 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv4 e_v7 s4 v5 v6
  rw [← Bridge.native_and] at h_v7
  case_done hinv5 hG with h_v7 in EoCases.__smtx_dt_cons_wf_rec.case_1 using

theorem case_2_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24smtx_5fdt_5fcons_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_cons_wf_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_cons_wf_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5fdt_5fcons_5fwf_5frec
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2eunit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_cons_wf_rec.case_2
  store_step with Store.native_bool_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_cons_wf_rec.case_2 using

/-- logos's `__smtx_dt_cons_wf_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5fcons_5fwf_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_cons_wf_rec x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_cons_wf_rec.case_0 x_a0 x_a1, EoCases.__smtx_dt_cons_wf_rec.case_1 x_a0 x_a1, EoCases.__smtx_dt_cons_wf_rec.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_dt_cons_wf_rec
  unfold EoCases.__smtx_dt_cons_wf_rec.case_0 EoCases.__smtx_dt_cons_wf_rec.case_1 EoCases.__smtx_dt_cons_wf_rec.case_2
  logos_eq

theorem body_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5fcons_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_cons_wf_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5fcons_5fwf_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdt_5fcons_5fwf_5frec
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  case_step with case_2_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hc0 hc1
  body_stuck hinv3 hG using hc0 hc1 hc2 in EoCases.__smtx_dt_cons_wf_rec.case_0 EoCases.__smtx_dt_cons_wf_rec.case_1 EoCases.__smtx_dt_cons_wf_rec.case_2 splitting x_a0 x_a1

theorem eo__24smtx_5fdt_5fcons_5fwf_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5fcons_5fwf_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5fcons_5fwf_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 991#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5fcons_5fwf_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_cons_wf_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_991 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_991 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5fcons_5fwf_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_inhabited.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_inhabited.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5finhabited
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_inhabited.case_0
  store_step with ih.eo__24smtx_5fdt_5fcons_5finhabited s v1 a1 _ _ hinv h64 hrem h_v1 h_a1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5fdt_5finhabited s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_or s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  rw [← Bridge.native_or] at h_v5
  case_done hinv3 hG with h_v5 in EoCases.__smtx_dt_inhabited.case_0 using

theorem case_1_eo__24smtx_5fdt_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_inhabited.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_inhabited.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5finhabited
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_inhabited.case_1
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_inhabited.case_1 using

/-- logos's `__smtx_dt_inhabited` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5finhabited.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_inhabited x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_inhabited.case_0 x_a0 x_a1, EoCases.__smtx_dt_inhabited.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_dt_inhabited
  unfold EoCases.__smtx_dt_inhabited.case_0 EoCases.__smtx_dt_inhabited.case_1
  logos_eq

theorem body_eo__24smtx_5fdt_5finhabited_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5finhabited s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_inhabited x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5finhabited.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdt_5finhabited
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdt_5finhabited_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdt_5finhabited_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dt_inhabited.case_0 EoCases.__smtx_dt_inhabited.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdt_5finhabited_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5finhabited.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5finhabited
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 992#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5finhabited s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_inhabited x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_992 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_992 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5finhabited_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_dt_num_sels.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__smtx_dt_num_sels.case_0 x_a0 x_a1 = some (__smtx_dt_num_sels y0 y1)
      | core.result.Result.Ok none => EoCases.__smtx_dt_num_sels.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5fnum_5fsels
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_num_sels.case_0
  pat_native_zero Store.native_pattern_nat_zero_spec s a1 h_a1 hinv h64 storing ⟨s1, hinv1⟩ growing hG carrying h_v1 in EoCases.__smtx_dt_num_sels.case_0
  store_step with ih.eo__24smtx_5fdtc_5fnum_5fsels s1 v1 _ hinv1 h64 (hG.rem hrem) h_v1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_a0 h_a1 h_v1 h_v2 hinv1 s1 v1 v2
  case_done hinv2 hG with h_v4 in EoCases.__smtx_dt_num_sels.case_0 using

theorem case_1_eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_dt_num_sels.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__smtx_dt_num_sels.case_1 x_a0 x_a1 = some (__smtx_dt_num_sels y0 y1)
      | core.result.Result.Ok none => EoCases.__smtx_dt_num_sels.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5fnum_5fsels
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_num_sels.case_1
  pat_destruct_lit Store.native_pattern_succ_spec s a1 h_a1 hinv h64 as ⟨v4, x_v4, h_v4⟩ storing ⟨s1, hinv1⟩ growing hG carrying h_v2 in EoCases.__smtx_dt_num_sels.case_1
  case_again hinv1 hG with h_v2 h_v4 in EoCases.__smtx_dt_num_sels.case_1 using

theorem case_2_eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_dt_num_sels.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__smtx_dt_num_sels.case_2 x_a0 x_a1 = some (__smtx_dt_num_sels y0 y1)
      | core.result.Result.Ok none => EoCases.__smtx_dt_num_sels.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5fdt_5fnum_5fsels
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_num_sels.case_2
  store_step with Store.native_nat_zero_spec s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_num_sels.case_2 using

/-- logos's `__smtx_dt_num_sels` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5fnum_5fsels.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_num_sels x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_num_sels.case_0 x_a0 x_a1, EoCases.__smtx_dt_num_sels.case_1 x_a0 x_a1, EoCases.__smtx_dt_num_sels.case_2 x_a0 x_a1] default) := by
  conv => lhs; unfold __smtx_dt_num_sels
  unfold EoCases.__smtx_dt_num_sels.case_0 EoCases.__smtx_dt_num_sels.case_1 EoCases.__smtx_dt_num_sels.case_2
  logos_eq

theorem step_eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__smtx_dt_num_sels x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __smtx_dt_num_sels x_a0 x_a1 = __smtx_dt_num_sels y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5fnum_5fsels.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24smtx_5fdt_5fnum_5fsels
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  round_step with case_0_eo__24smtx_5fdt_5fnum_5fsels_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using
  round_step with case_1_eo__24smtx_5fdt_5fnum_5fsels_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hc0
  round_step with case_2_eo__24smtx_5fdt_5fnum_5fsels_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hc0 hc1
  round_stuck hinv4 hG using hc0 hc1 hc2 in EoCases.__smtx_dt_num_sels.case_0 EoCases.__smtx_dt_num_sels.case_1 EoCases.__smtx_dt_num_sels.case_2 splitting x_a0 x_a1

theorem body_eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_num_sels x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24smtx_5fdt_5fnum_5fsels s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_num_sels x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24smtx_5fdt_5fnum_5fsels body_eo__24smtx_5fdt_5fnum_5fsels_loop
  step with step_eo__24smtx_5fdt_5fnum_5fsels_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24smtx_5fdt_5fnum_5fsels at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24smtx_5fdt_5fnum_5fsels_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5fnum_5fsels.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5fnum_5fsels
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 993#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5fnum_5fsels s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_num_sels x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_993 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_993 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5fnum_5fsels_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_resolve.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_resolve.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5fresolve
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_resolve.case_0
  store_step with ih.eo__24smtx_5fdtc_5fresolve s v1 a1 _ _ hinv h64 hrem h_v1 h_a1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5fdt_5fresolve s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5fdt_2esum.construct s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_dt_resolve.case_0 using

theorem case_1_eo__24smtx_5fdt_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_resolve.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_resolve.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5fresolve
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_resolve.case_1
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s1 e_v1 (by rw [he_v1]; exact empty_args) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 he_v1 hinv1 e_v1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_resolve.case_1 using

/-- logos's `__smtx_dt_resolve` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5fresolve.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_resolve x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_resolve.case_0 x_a0 x_a1, EoCases.__smtx_dt_resolve.case_1 x_a0 x_a1] default) := by
  conv => lhs; unfold __smtx_dt_resolve
  unfold EoCases.__smtx_dt_resolve.case_0 EoCases.__smtx_dt_resolve.case_1
  logos_eq

theorem body_eo__24smtx_5fdt_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_resolve x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5fresolve.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdt_5fresolve
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdt_5fresolve_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdt_5fresolve_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dt_resolve.case_0 EoCases.__smtx_dt_resolve.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdt_5fresolve_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5fresolve.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5fresolve
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 994#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5fresolve s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_resolve x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_994 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_994 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5fresolve_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdt_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdt_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_wf_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_wf_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdt_5fwf_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dt_wf_rec.case_0
  store_step with ih.eo__24smtx_5fdt_5fcons_5fwf_5frec s a0 v1 _ _ hinv h64 hrem h_a0 h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v2 dropping h_a1 h_v1 v1
  store_step with ih.eo__24smtx_5fdt_5fwf_5frec s1 a0 v2 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_a0 h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_and s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  rw [← Bridge.native_and] at h_v5
  case_done hinv3 hG with h_v5 in EoCases.__smtx_dt_wf_rec.case_0 using

theorem case_1_eo__24smtx_5fdt_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdt_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dt_wf_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dt_wf_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdt_5fwf_5frec
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdt_2enull.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dt_wf_rec.case_1
  store_step with Store.native_bool_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dt_wf_rec.case_1 using

/-- logos's `__smtx_dt_wf_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdt_5fwf_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dt_wf_rec x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dt_wf_rec.case_0 x_a0 x_a1, EoCases.__smtx_dt_wf_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_dt_wf_rec
  unfold EoCases.__smtx_dt_wf_rec.case_0 EoCases.__smtx_dt_wf_rec.case_1
  logos_eq

theorem body_eo__24smtx_5fdt_5fwf_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdt_5fwf_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dt_wf_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdt_5fwf_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdt_5fwf_5frec
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdt_5fwf_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdt_5fwf_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dt_wf_rec.case_0 EoCases.__smtx_dt_wf_rec.case_1 splitting x_a0 x_a1

theorem eo__24smtx_5fdt_5fwf_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdt_5fwf_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdt_5fwf_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 995#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdt_5fwf_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dt_wf_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_995 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_995 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdt_5fwf_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdtc_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24smtx_5fdtc_5fnum_5fsels s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dtc_num_sels.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dtc_num_sels.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdtc_5fnum_5fsels
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dtc_num_sels.case_0
  store_step with ih.eo__24smtx_5fdtc_5fnum_5fsels s v2 _ hinv h64 hrem h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 v1 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_nat_succ s1 e_v4 (by rw [he_v4]; rfl) h_v3 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v3 he_v4 hinv1 e_v4 s1 v3
  case_done hinv2 hG with h_v4 in EoCases.__smtx_dtc_num_sels.case_0 using

theorem case_1_eo__24smtx_5fdtc_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24smtx_5fdtc_5fnum_5fsels s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dtc_num_sels.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dtc_num_sels.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdtc_5fnum_5fsels
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2eunit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dtc_num_sels.case_1
  store_step with Store.native_nat_zero_spec s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dtc_num_sels.case_1 using

/-- logos's `__smtx_dtc_num_sels` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdtc_5fnum_5fsels.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __smtx_dtc_num_sels x_a0 =
      (firstSome [EoCases.__smtx_dtc_num_sels.case_0 x_a0, EoCases.__smtx_dtc_num_sels.case_1 x_a0] default) := by
  conv => lhs; unfold __smtx_dtc_num_sels
  unfold EoCases.__smtx_dtc_num_sels.case_0 EoCases.__smtx_dtc_num_sels.case_1
  logos_eq

theorem body_eo__24smtx_5fdtc_5fnum_5fsels_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24smtx_5fdtc_5fnum_5fsels s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dtc_num_sels x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdtc_5fnum_5fsels.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24smtx_5fdtc_5fnum_5fsels
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdtc_5fnum_5fsels_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  case_step with case_1_eo__24smtx_5fdtc_5fnum_5fsels_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__smtx_dtc_num_sels.case_0 EoCases.__smtx_dtc_num_sels.case_1 splitting x_a0

theorem eo__24smtx_5fdtc_5fnum_5fsels_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdtc_5fnum_5fsels.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24smtx_5fdtc_5fnum_5fsels
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 996#u32 _ [a0] rfl
    (fun s1 => body_eo__24smtx_5fdtc_5fnum_5fsels s1 a0) (fun s' t => Represents.rep s' t (__smtx_dtc_num_sels x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_996 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_996 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdtc_5fnum_5fsels_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fdtc_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24smtx_5fdtc_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dtc_resolve.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dtc_resolve.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fdtc_5fresolve
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dtc_resolve.case_0
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eTypeRef.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__smtx_dtc_resolve.case_0
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s e_v5 (by rw [he_v5]; rfl) h_v4 h_a1 hinv h64 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 h_v4 he_v5 e_v5 v1 v4
  store_step with ih.eo__24smtx_5fdtc_5fresolve s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2econs.construct s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__smtx_dtc_resolve.case_0 using

theorem case_1_eo__24smtx_5fdtc_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24smtx_5fdtc_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dtc_resolve.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dtc_resolve.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fdtc_5fresolve
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_dtc_resolve.case_1
  store_step with ih.eo__24smtx_5fdtc_5fresolve s v2 a1 _ _ hinv h64 hrem h_v2 h_a1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_a1 h_v2 v2
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2econs.construct s1 e_v4 (by rw [he_v4]; rfl) h_v1 h_v3 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__smtx_dtc_resolve.case_1 using

theorem case_2_eo__24smtx_5fdtc_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24smtx_5fdtc_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_dtc_resolve.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_dtc_resolve.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5fdtc_5fresolve
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2eunit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_dtc_resolve.case_2
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo__24emb_5fdtc_2eunit.construct s1 e_v1 (by rw [he_v1]; exact empty_args) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 he_v1 hinv1 e_v1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_dtc_resolve.case_2 using

/-- logos's `__smtx_dtc_resolve` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fdtc_5fresolve.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __smtx_dtc_resolve x_a0 x_a1 =
      (firstSome [EoCases.__smtx_dtc_resolve.case_0 x_a0 x_a1, EoCases.__smtx_dtc_resolve.case_1 x_a0 x_a1, EoCases.__smtx_dtc_resolve.case_2 x_a0 x_a1] default) := by
  conv => lhs; unfold __smtx_dtc_resolve
  unfold EoCases.__smtx_dtc_resolve.case_0 EoCases.__smtx_dtc_resolve.case_1 EoCases.__smtx_dtc_resolve.case_2
  logos_eq

theorem body_eo__24smtx_5fdtc_5fresolve_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24smtx_5fdtc_5fresolve s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_dtc_resolve x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fdtc_5fresolve.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24smtx_5fdtc_5fresolve
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fdtc_5fresolve_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using
  case_step with case_1_eo__24smtx_5fdtc_5fresolve_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hc0
  case_step with case_2_eo__24smtx_5fdtc_5fresolve_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hc0 hc1
  body_stuck hinv3 hG using hc0 hc1 hc2 in EoCases.__smtx_dtc_resolve.case_0 EoCases.__smtx_dtc_resolve.case_1 EoCases.__smtx_dtc_resolve.case_2 splitting x_a0 x_a1

theorem eo__24smtx_5fdtc_5fresolve_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fdtc_5fresolve.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24smtx_5fdtc_5fresolve
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 997#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24smtx_5fdtc_5fresolve s1 a0 a1) (fun s' t => Represents.rep s' t (__smtx_dtc_resolve x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_997 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_997 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fdtc_5fresolve_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_0 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_inhabited_type.case_0
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_inhabited_type.case_0 using

theorem case_1_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_1 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eMap.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_inhabited_type.case_1
  case_again hinv hG with h_v2 in EoCases.__smtx_inhabited_type.case_1 using

theorem case_2_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_2_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_2 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eDatatype.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_inhabited_type.case_2
  store_step with ih.eo__24smtx_5fdecl_5finhabited s v1 v2 _ _ hinv h64 hrem h_v1 h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 v1 v2
  case_done hinv1 hG with h_v3 in EoCases.__smtx_inhabited_type.case_2 using

theorem case_3_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_3_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_3 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eTypeRef.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_inhabited_type.case_3
  store_step with Store.native_bool_spec s false hinv h64 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  case_done hinv1 hG with h_v2 in EoCases.__smtx_inhabited_type.case_3 using

theorem case_4_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_4_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_4 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eDtcAppType.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_inhabited_type.case_4
  store_step with Store.native_bool_spec s false hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 v1 v2
  case_done hinv1 hG with h_v3 in EoCases.__smtx_inhabited_type.case_4 using

theorem case_5_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_5_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_inhabited_type.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_inhabited_type.case_5 x_a0 = some (__smtx_inhabited_type y0)
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__smtx_inhabited_type.case_5 using

theorem cases_0_0_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_0_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] d = __smtx_inhabited_type y0
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_0 x_a0 = none ∧ EoCases.__smtx_inhabited_type.case_1 x_a0 = none ∧ EoCases.__smtx_inhabited_type.case_2 x_a0 = none ∧ EoCases.__smtx_inhabited_type.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  group_round_step with case_0_eo__24smtx_5finhabited_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] = [] ++ [EoCases.__smtx_inhabited_type.case_0 x_a0] ++ [EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using
  group_round_step with case_1_eo__24smtx_5finhabited_5ftype_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] = [EoCases.__smtx_inhabited_type.case_0 x_a0] ++ [EoCases.__smtx_inhabited_type.case_1 x_a0] ++ [EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hl_0
  group_round_step with case_2_eo__24smtx_5finhabited_5ftype_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] = [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0] ++ [EoCases.__smtx_inhabited_type.case_2 x_a0] ++ [EoCases.__smtx_inhabited_type.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hl_0 hl_1
  group_round_step with case_3_eo__24smtx_5finhabited_5ftype_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] = [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0] ++ [EoCases.__smtx_inhabited_type.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_1_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] d = __smtx_inhabited_type y0
      | core.result.Result.Ok none => EoCases.__smtx_inhabited_type.case_4 x_a0 = none ∧ EoCases.__smtx_inhabited_type.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  group_round_step with case_4_eo__24smtx_5finhabited_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] = [] ++ [EoCases.__smtx_inhabited_type.case_4 x_a0] ++ [EoCases.__smtx_inhabited_type.case_5 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using
  group_round_step with case_5_eo__24smtx_5finhabited_5ftype_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] = [EoCases.__smtx_inhabited_type.case_4 x_a0] ++ [EoCases.__smtx_inhabited_type.case_5 x_a0] ++ [] from rfl)
    otherwise ⟨hl_5⟩ using hl_4
  group_none hinv2 hG with ⟨hl_4, hl_5⟩

/-- logos's `__smtx_inhabited_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5finhabited_5ftype.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __smtx_inhabited_type x_a0 =
      (firstSome [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0, EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_inhabited_type
  unfold EoCases.__smtx_inhabited_type.case_0 EoCases.__smtx_inhabited_type.case_1 EoCases.__smtx_inhabited_type.case_2 EoCases.__smtx_inhabited_type.case_3 EoCases.__smtx_inhabited_type.case_4 EoCases.__smtx_inhabited_type.case_5
  logos_eq

theorem step_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__smtx_inhabited_type x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __smtx_inhabited_type x_a0 = __smtx_inhabited_type y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5finhabited_5ftype.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24smtx_5finhabited_5ftype
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  body_group_round_step with cases_0_0_eo__24smtx_5finhabited_5ftype_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 hbud
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0, EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] = [] ++ [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] ++ [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using
  body_group_round_step with cases_0_1_eo__24smtx_5finhabited_5ftype_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 hbud
    split (show [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0, EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] = [EoCases.__smtx_inhabited_type.case_0 x_a0, EoCases.__smtx_inhabited_type.case_1 x_a0, EoCases.__smtx_inhabited_type.case_2 x_a0, EoCases.__smtx_inhabited_type.case_3 x_a0] ++ [EoCases.__smtx_inhabited_type.case_4 x_a0, EoCases.__smtx_inhabited_type.case_5 x_a0] ++ [] from rfl)
    otherwise ⟨hl_4, hl_5⟩ using hl_0 hl_1 hl_2 hl_3
  round_stuck hinv3 hG using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 in EoCases.__smtx_inhabited_type.case_0 EoCases.__smtx_inhabited_type.case_1 EoCases.__smtx_inhabited_type.case_2 EoCases.__smtx_inhabited_type.case_3 EoCases.__smtx_inhabited_type.case_4 EoCases.__smtx_inhabited_type.case_5 splitting x_a0

theorem body_eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_inhabited_type x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24smtx_5finhabited_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_inhabited_type x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24smtx_5finhabited_5ftype body_eo__24smtx_5finhabited_5ftype_loop
  step with step_eo__24smtx_5finhabited_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24smtx_5finhabited_5ftype at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24smtx_5finhabited_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5finhabited_5ftype.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24smtx_5finhabited_5ftype
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 998#u32 _ [a0] rfl
    (fun s1 => body_eo__24smtx_5finhabited_5ftype s1 a0) (fun s' t => Represents.rep s' t (__smtx_inhabited_type x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_998 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_998 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5finhabited_5ftype_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fret_5ftypeof_5fsel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    case_0_eo__24smtx_5fret_5ftypeof_5fsel s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_ret_typeof_sel.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_ret_typeof_sel.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fret_5ftypeof_5fsel
  have hG := Store.Grows.refl s
  store_step with ih.eo__24smtx_5fdd_5flookup s a0 a1 _ _ hinv h64 hrem h_a0 h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_a0
  store_step with ih.eo__24smtx_5fdt_5fresolve s1 v0 a1 _ _ hinv1 h64 (hG.rem hrem) h_v0 h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  store_step with ih.eo__24smtx_5fret_5ftypeof_5fsel_5frec s2 v1 a2 a3 _ _ _ hinv2 h64 (hG.rem hrem) h_v1 h_a2 h_a3 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a2 h_a3 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__smtx_ret_typeof_sel.case_0 using

/-- logos's `__smtx_ret_typeof_sel` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fret_5ftypeof_5fsel.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __smtx_ret_typeof_sel x_a0 x_a1 x_a2 x_a3 =
      (firstSome [EoCases.__smtx_ret_typeof_sel.case_0 x_a0 x_a1 x_a2 x_a3] default) := by
  conv => lhs; unfold __smtx_ret_typeof_sel
  unfold EoCases.__smtx_ret_typeof_sel.case_0
  logos_eq

theorem body_eo__24smtx_5fret_5ftypeof_5fsel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24smtx_5fret_5ftypeof_5fsel s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_ret_typeof_sel x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fret_5ftypeof_5fsel.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24smtx_5fret_5ftypeof_5fsel
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5fret_5ftypeof_5fsel_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using
  body_stuck hinv1 hG using hc0 in EoCases.__smtx_ret_typeof_sel.case_0 splitting x_a0 x_a1 x_a2 x_a3

theorem eo__24smtx_5fret_5ftypeof_5fsel_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fret_5ftypeof_5fsel.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24smtx_5fret_5ftypeof_5fsel
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24smtx_5fret_5ftypeof_5fsel s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__smtx_ret_typeof_sel x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fret_5ftypeof_5fsel_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    case_0_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_ret_typeof_sel_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__smtx_ret_typeof_sel_rec.case_0 x_a0 x_a1 x_a2 = some (__smtx_ret_typeof_sel_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__smtx_ret_typeof_sel_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5fret_5ftypeof_5fsel_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_ret_typeof_sel_rec.case_0
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__smtx_ret_typeof_sel_rec.case_0
  pat_native_zero Store.native_pattern_nat_zero_spec s a1 h_a1 hinv h64 storing ⟨s1, hinv1⟩ growing hG carrying h_a2 h_v4 in EoCases.__smtx_ret_typeof_sel_rec.case_0
  pat_native_zero Store.native_pattern_nat_zero_spec s1 a2 h_a2 hinv1 h64 storing ⟨s2, hinv2⟩ growing hG carrying h_v4 in EoCases.__smtx_ret_typeof_sel_rec.case_0
  case_done hinv2 hG with h_v4 in EoCases.__smtx_ret_typeof_sel_rec.case_0 using

theorem case_1_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    case_1_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_ret_typeof_sel_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__smtx_ret_typeof_sel_rec.case_1 x_a0 x_a1 x_a2 = some (__smtx_ret_typeof_sel_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__smtx_ret_typeof_sel_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5fret_5ftypeof_5fsel_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_ret_typeof_sel_rec.case_1
  pat_destruct CtorSpec.eo__24emb_5fdtc_2econs.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__smtx_ret_typeof_sel_rec.case_1
  pat_native_zero Store.native_pattern_nat_zero_spec s a1 h_a1 hinv h64 storing ⟨s1, hinv1⟩ growing hG carrying h_a2 h_v2 h_v5 in EoCases.__smtx_ret_typeof_sel_rec.case_1
  pat_destruct_lit Store.native_pattern_succ_spec s1 a2 h_a2 hinv1 h64 as ⟨v8, x_v8, h_v8⟩ storing ⟨s2, hinv2⟩ growing hG carrying h_v2 h_v5 in EoCases.__smtx_ret_typeof_sel_rec.case_1
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5fdt_2esum.construct s2 e_v9 (by rw [he_v9]; rfl) h_v5 h_v2 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v8 dropping h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 he_v9 hinv1 hinv2 e_v9 s1 s2 v1 v2 v4 v5
  store_step with Store.native_nat_zero_spec s3 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v8 h_v9 dropping hinv3 s3
  case_again hinv4 hG with h_v9 h_v10 h_v8 in EoCases.__smtx_ret_typeof_sel_rec.case_1 using

theorem case_2_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    case_2_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_ret_typeof_sel_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__smtx_ret_typeof_sel_rec.case_2 x_a0 x_a1 x_a2 = some (__smtx_ret_typeof_sel_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__smtx_ret_typeof_sel_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5fret_5ftypeof_5fsel_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fdt_2esum.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_ret_typeof_sel_rec.case_2
  pat_destruct_lit Store.native_pattern_succ_spec s a1 h_a1 hinv h64 as ⟨v4, x_v4, h_v4⟩ storing ⟨s1, hinv1⟩ growing hG carrying h_a2 h_v2 in EoCases.__smtx_ret_typeof_sel_rec.case_2
  case_again hinv1 hG with h_v2 h_v4 h_a2 in EoCases.__smtx_ret_typeof_sel_rec.case_2 using

theorem case_3_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    case_3_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_ret_typeof_sel_rec.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          EoCases.__smtx_ret_typeof_sel_rec.case_3 x_a0 x_a1 x_a2 = some (__smtx_ret_typeof_sel_rec y0 y1 y2)
      | core.result.Result.Ok none => EoCases.__smtx_ret_typeof_sel_rec.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24smtx_5fret_5ftypeof_5fsel_5frec
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping he_v0 e_v0
  case_done hinv1 hG with h_v0 in EoCases.__smtx_ret_typeof_sel_rec.case_3 using

/-- logos's `__smtx_ret_typeof_sel_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5fret_5ftypeof_5fsel_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2 =
      (firstSome [EoCases.__smtx_ret_typeof_sel_rec.case_0 x_a0 x_a1 x_a2, EoCases.__smtx_ret_typeof_sel_rec.case_1 x_a0 x_a1 x_a2, EoCases.__smtx_ret_typeof_sel_rec.case_2 x_a0 x_a1 x_a2, EoCases.__smtx_ret_typeof_sel_rec.case_3 x_a0 x_a1 x_a2] default) := by
  conv => lhs; unfold __smtx_ret_typeof_sel_rec
  unfold EoCases.__smtx_ret_typeof_sel_rec.case_0 EoCases.__smtx_ret_typeof_sel_rec.case_1 EoCases.__smtx_ret_typeof_sel_rec.case_2 EoCases.__smtx_ret_typeof_sel_rec.case_3
  logos_eq

theorem step_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    step_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _) (u2 : Term) (y2 : _), arr.val = [u0, u1, u2] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧ Represents.rep s' u2 y2 ∧
          __smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2 = __smtx_ret_typeof_sel_rec y0 y1 y2
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5fret_5ftypeof_5fsel_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold step_eo__24smtx_5fret_5ftypeof_5fsel_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1 h_a2
  round_step with case_0_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using
  round_step with case_1_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hc0
  round_step with case_2_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hc0 hc1
  round_step with case_3_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec n ih s4 a0 a1 a2 x_a0 x_a1 x_a2 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 hbud using hc0 hc1 hc2
  round_stuck hinv5 hG using hc0 hc1 hc2 hc3 in EoCases.__smtx_ret_typeof_sel_rec.case_0 EoCases.__smtx_ret_typeof_sel_rec.case_1 EoCases.__smtx_ret_typeof_sel_rec.case_2 EoCases.__smtx_ret_typeof_sel_rec.case_3 splitting x_a0 x_a1 x_a2

theorem body_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 a2 : Term) (s : Store) (x_a0 : _) (x_a1 : _) (x_a2 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 → Represents.rep s a2 x_a2 →
      body_eo__24smtx_5fret_5ftypeof_5fsel_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 a2 s x_a0 x_a1 x_a2 le_rfl hinv hrem h_a0 h_a1 h_a2
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 a2 s x_a0 x_a1 x_a2 hk hinv hrem h_a0 h_a1 h_a2
  unfold body_eo__24smtx_5fret_5ftypeof_5fsel_5frec body_eo__24smtx_5fret_5ftypeof_5fsel_5frec_loop
  step with step_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24smtx_5fret_5ftypeof_5fsel_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5fret_5ftypeof_5fsel_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24smtx_5fret_5ftypeof_5fsel_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1000#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24smtx_5fret_5ftypeof_5fsel_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__smtx_ret_typeof_sel_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_1000 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1000 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5fret_5ftypeof_5fsel_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24smtx_5ftype_5fwf_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24smtx_5ftype_5fwf s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_type_wf.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_type_wf.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24smtx_5ftype_5fwf
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__smtx_type_wf.case_0
  store_step with Store.native_bool_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__smtx_type_wf.case_0 using

theorem case_1_eo__24smtx_5ftype_5fwf_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24smtx_5ftype_5fwf s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_type_wf.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_type_wf.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24smtx_5ftype_5fwf
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5ftsm_2eFunType.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_type_wf.case_1
  store_step with ih.eo__24smtx_5ftype_5fwf_5fcomponent s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftype_5fwf s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_and s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  rw [← Bridge.native_and] at h_v5
  case_done hinv3 hG with h_v5 in EoCases.__smtx_type_wf.case_1 using

theorem case_2_eo__24smtx_5ftype_5fwf_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_2_eo__24smtx_5ftype_5fwf s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__smtx_type_wf.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__smtx_type_wf.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24smtx_5ftype_5fwf
  have hG := Store.Grows.refl s
  store_step with ih.eo__24smtx_5ftype_5fwf_5fcomponent s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  case_done hinv1 hG with h_v0 in EoCases.__smtx_type_wf.case_2 using

/-- logos's `__smtx_type_wf` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24smtx_5ftype_5fwf.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __smtx_type_wf x_a0 =
      (firstSome [EoCases.__smtx_type_wf.case_0 x_a0, EoCases.__smtx_type_wf.case_1 x_a0, EoCases.__smtx_type_wf.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __smtx_type_wf
  unfold EoCases.__smtx_type_wf.case_0 EoCases.__smtx_type_wf.case_1 EoCases.__smtx_type_wf.case_2
  logos_eq

theorem body_eo__24smtx_5ftype_5fwf_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24smtx_5ftype_5fwf s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__smtx_type_wf x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24smtx_5ftype_5fwf.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24smtx_5ftype_5fwf
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24smtx_5ftype_5fwf_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  case_step with case_1_eo__24smtx_5ftype_5fwf_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hc0
  case_step with case_2_eo__24smtx_5ftype_5fwf_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hc0 hc1
  body_stuck hinv3 hG using hc0 hc1 hc2 in EoCases.__smtx_type_wf.case_0 EoCases.__smtx_type_wf.case_1 EoCases.__smtx_type_wf.case_2 splitting x_a0

theorem eo__24smtx_5ftype_5fwf_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24smtx_5ftype_5fwf.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24smtx_5ftype_5fwf
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1001#u32 _ [a0] rfl
    (fun s1 => body_eo__24smtx_5ftype_5fwf s1 a0) (fun s' t => Represents.rep s' t (__smtx_type_wf x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1001 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1001 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24smtx_5ftype_5fwf_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
