module
public import $PROOFS$.Head
public import $PROOFS$.Part29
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

set_option maxHeartbeats 4350000 in
theorem case_0_eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a2 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v10, x_v10, h_v10⟩ else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v10 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v14, s2, hinv2, h_v14⟩ growing hG carrying h_a0 h_v4 h_v7 h_v12 h_v13 dropping h_a2 h_v10 h_v6 h_v8 hinv1 s1 v10 v6 v8
  pat_same v12 v14 with h_v12 h_v14 using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v13 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v19 h_v20 dropping h_v12 h_v13 h_v14 h_v16 hinv2 s2 v12 v13 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v23 h_v24 dropping h_v19 h_v20 h_v21 hinv3 s3 v19 v20 v21
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_concat_cprop.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v24 dropping h_v23 h_v25 hinv4 s4 v23 v25
  pat_same v17 v26 with h_v17 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_concat_cprop.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v17 h_v26 hinv5 s5 v17 v26
  have h_ite_v34 := (show if_0_eo__24eo_5fprog_5fconcat_5fcprop s6 a0 v4 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_a0 with ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩
    · ite_branch hbv_28
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping
      step as ⟨e_v30, he_v30⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v30 (by rw [he_v30]; rfl) h_v29 h_v4 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping h_v29 he_v30 e_v30 v29
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s9 e_v31 (by rw [he_v31]; rfl) h_v28 h_v30 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v31, s10, hinv10, h_v31⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v28 h_v30 he_v31 e_v31 v28 v30
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_28 h_v31)
    · ite_branch hbv_28
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping
      step as ⟨e_v33, he_v33⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v33 (by rw [he_v33]; rfl) h_v32 h_v4 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v32 he_v33 e_v33 v32
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_28 h_v33)
    · ite_branch hbv_28
      ite_stuck hinv6 hG with hx_28)
  store_step with h_ite_v34 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_ite_v34 hinv6 s6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v34 dropping hinv7 s7
  step as ⟨e_v36, he_v36⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s8 e_v36 (by rw [he_v36]; rfl) h_v27 h_v34 h_v35 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v27 h_v34 h_v35 he_v36 hinv8 e_v36 s8 v27 v34 v35
  store_step with ih.eo__24str_5fvalue_5flen s9 v36 _ hinv9 h64 (hG.rem hrem) h_v36 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v36 hinv9 s9 v36
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v37 dropping hinv10 s10
  step as ⟨e_v39, he_v39⟩
  store_step with Store.builtin_spec_gt s11 e_v39 (by rw [he_v39]; rfl) h_v37 h_v38 hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v37 h_v38 he_v39 hinv11 e_v39 s11 v37 v38
  store_step with Store.literal_boolean_spec s12 true hinv12 h64 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v39 dropping hinv12 s12
  have h_req_v912 := (show requires_94_eo__24eo_5fprog_5fconcat_5fcprop s13 v39 v40 a0 v4 v7 v24 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_94_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s13
    req_same v39 v40 with h_v39 h_v40 using hinv13 hG
    req_stuck h_v39 as hq_v39 using hinv13 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v39 h_v40 hinv13 s13 v39 v40
    have h_ite_v48 := (show if_1_eo__24eo_5fprog_5fconcat_5fcprop s14 a0 v4 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_1_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s14
      rcases Store.boolean_value_term h_a0 with ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩ | ⟨hx_42, hbv_42⟩
      · ite_branch hbv_42
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 h_v42 dropping
        step as ⟨e_v44, he_v44⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s16 e_v44 (by rw [he_v44]; rfl) h_v43 h_v4 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 h_v42 dropping h_v43 he_v44 e_v44 v43
        step as ⟨e_v45, he_v45⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s17 e_v45 (by rw [he_v45]; rfl) h_v42 h_v44 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 dropping h_v42 h_v44 he_v45 e_v45 v42 v44
        ite_done hinv18 hG with (eo_ite_true_rep _ hx_42 h_v45)
      · ite_branch hbv_42
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v46, s15, hinv15, h_v46⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 dropping
        step as ⟨e_v47, he_v47⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s15 e_v47 (by rw [he_v47]; rfl) h_v46 h_v4 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v47, s16, hinv16, h_v47⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 dropping h_v46 he_v47 e_v47 v46
        ite_done hinv16 hG with (eo_ite_false_rep _ hx_42 h_v47)
      · ite_branch hbv_42
        ite_stuck hinv14 hG with hx_42)
    store_step with h_ite_v48 as ⟨v48, s15, hinv15, h_v48⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 dropping h_ite_v48 hinv14 s14
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by rfl) hinv15 h64 as ⟨v49, s16, hinv16, h_v49⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v41 h_v48 dropping hinv15 s15
    step as ⟨e_v50, he_v50⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s16 e_v50 (by rw [he_v50]; rfl) h_v41 h_v48 h_v49 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v50, s17, hinv17, h_v50⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v41 h_v48 h_v49 he_v50 hinv16 e_v50 s16 v41 v48 v49
    store_step with ih.eo__24str_5fvalue_5flen s17 v50 _ hinv17 h64 (hG.rem hrem) h_v50 as ⟨v51, s18, hinv18, h_v51⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v50 hinv17 s17 v50
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s18 1#u32 (1) (by rfl) hinv18 h64 as ⟨v52, s19, hinv19, h_v52⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v51 dropping hinv18 s18
    step as ⟨e_v53, he_v53⟩
    store_step with Store.builtin_spec_is_eq s19 e_v53 (by rw [he_v53]; rfl) h_v51 h_v52 hinv19 h64 as ⟨v53, s20, hinv20, h_v53⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v51 h_v52 he_v53 hinv19 e_v53 s19 v51 v52
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s20 hinv20 h64 as ⟨v54, s21, hinv21, h_v54⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 dropping hinv20 s20
    have h_ite_v61 := (show if_2_eo__24eo_5fprog_5fconcat_5fcprop s21 a0 v7 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_2_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s21
      rcases Store.boolean_value_term h_a0 with ⟨hx_55, hbv_55⟩ | ⟨hx_55, hbv_55⟩ | ⟨hx_55, hbv_55⟩
      · ite_branch hbv_55
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v55, s22, hinv22, h_v55⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v56, s23, hinv23, h_v56⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 h_v55 dropping
        step as ⟨e_v57, he_v57⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v57 (by rw [he_v57]; rfl) h_v56 h_v7 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s24, hinv24, h_v57⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 h_v55 dropping h_v56 he_v57 e_v57 v56
        step as ⟨e_v58, he_v58⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s24 e_v58 (by rw [he_v58]; rfl) h_v55 h_v57 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 dropping h_v55 h_v57 he_v58 e_v58 v55 v57
        ite_done hinv25 hG with (eo_ite_true_rep _ hx_55 h_v58)
      · ite_branch hbv_55
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v59, s22, hinv22, h_v59⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 dropping
        step as ⟨e_v60, he_v60⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s22 e_v60 (by rw [he_v60]; rfl) h_v59 h_v7 hinv22 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v60, s23, hinv23, h_v60⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 dropping h_v59 he_v60 e_v60 v59
        ite_done hinv23 hG with (eo_ite_false_rep _ hx_55 h_v60)
      · ite_branch hbv_55
        ite_stuck hinv21 hG with hx_55)
    store_step with h_ite_v61 as ⟨v61, s22, hinv22, h_v61⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 dropping h_ite_v61 hinv21 s21
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s22 1#u32 (1) (by rfl) hinv22 h64 as ⟨v62, s23, hinv23, h_v62⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 h_v54 h_v61 dropping hinv22 s22
    step as ⟨e_v63, he_v63⟩
    store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s23 e_v63 (by rw [he_v63]; rfl) h_v54 h_v61 h_v62 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v63, s24, hinv24, h_v63⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 dropping h_v54 h_v61 h_v62 he_v63 hinv23 e_v63 s23 v54 v61 v62
    store_step with ih.eo__24str_5fvalue_5flen s24 v63 _ hinv24 h64 (hG.rem hrem) h_v63 as ⟨v64, s25, hinv25, h_v64⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 dropping h_v63 hinv24 s24 v63
    step as ⟨e_v65, he_v65⟩
    store_step with Store.builtin_spec_is_z s25 e_v65 (by rw [he_v65]; rfl) h_v64 hinv25 h64 as ⟨v65, s26, hinv26, h_v65⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v53 dropping h_v64 he_v65 hinv25 e_v65 s25 v64
    step as ⟨e_v66, he_v66⟩
    store_step with Store.builtin_spec_or s26 e_v66 (by rw [he_v66]; rfl) h_v53 h_v65 hinv26 h64 as ⟨v66, s27, hinv27, h_v66⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v53 h_v65 he_v66 hinv26 e_v66 s26 v53 v65
    store_step with Store.literal_boolean_spec s27 true hinv27 h64 as ⟨v67, s28, hinv28, h_v67⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v66 dropping hinv27 s27
    have h_req_v911 := (show requires_92_eo__24eo_5fprog_5fconcat_5fcprop s28 v66 v67 a0 v7 v24 v4 ⦃ r s' => s'.Inv ∧ s28.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_92_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s28
      req_same v66 v67 with h_v66 h_v67 using hinv28 hG
      req_stuck h_v66 as hq_v66 using hinv28 hG
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v68, s29, hinv29, h_v68⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v66 h_v67 hinv28 s28 v66 v67
      have h_ite_v75 := (show if_3_eo__24eo_5fprog_5fconcat_5fcprop s29 a0 v7 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_3_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s29
        rcases Store.boolean_value_term h_a0 with ⟨hx_69, hbv_69⟩ | ⟨hx_69, hbv_69⟩ | ⟨hx_69, hbv_69⟩
        · ite_branch hbv_69
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v69, s30, hinv30, h_v69⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 dropping
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v70, s31, hinv31, h_v70⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 h_v69 dropping
          step as ⟨e_v71, he_v71⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s31 e_v71 (by rw [he_v71]; rfl) h_v70 h_v7 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v71, s32, hinv32, h_v71⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 h_v69 dropping h_v70 he_v71 e_v71 v70
          step as ⟨e_v72, he_v72⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s32 e_v72 (by rw [he_v72]; rfl) h_v69 h_v71 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v72, s33, hinv33, h_v72⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 dropping h_v69 h_v71 he_v72 e_v72 v69 v71
          ite_done hinv33 hG with (eo_ite_true_rep _ hx_69 h_v72)
        · ite_branch hbv_69
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s29 hinv29 h64 as ⟨v73, s30, hinv30, h_v73⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 dropping
          step as ⟨e_v74, he_v74⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v74 (by rw [he_v74]; rfl) h_v73 h_v7 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v74, s31, hinv31, h_v74⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 dropping h_v73 he_v74 e_v74 v73
          ite_done hinv31 hG with (eo_ite_false_rep _ hx_69 h_v74)
        · ite_branch hbv_69
          ite_stuck hinv29 hG with hx_69)
      store_step with h_ite_v75 as ⟨v75, s30, hinv30, h_v75⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 dropping h_ite_v75 hinv29 s29
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v76, s31, hinv31, h_v76⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v68 h_v75 dropping hinv30 s30
      step as ⟨e_v77, he_v77⟩
      store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v77 (by rw [he_v77]; rfl) h_v68 h_v75 h_v76 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v77, s32, hinv32, h_v77⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v68 h_v75 h_v76 he_v77 hinv31 e_v77 s31 v68 v75 v76
      have h_req_v910 := (show requires_91_eo__24eo_5fprog_5fconcat_5fcprop s32 v77 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s32.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_91_eo__24eo_5fprog_5fconcat_5fcprop
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s32
        req_same v77 v24 with h_v77 h_v24 using hinv32 hG
        req_stuck h_v77 as hq_v77 using hinv32 hG
        store_step with CtorSpec.eo__3d.constant s32 hinv32 h64 as ⟨v78, s33, hinv33, h_v78⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v77 hinv32 s32 v77
        store_step with Store.apply_rep s33 v78 v24 _ _ hinv33 h64 h_v78 h_v24 (by ns_tac) (by ns_tac) as ⟨v79, s34, hinv34, h_v79⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v78 hinv33 s33 v78
        have h_ite_v908 := (show if_90_eo__24eo_5fprog_5fconcat_5fcprop s34 a0 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_90_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s34
          rcases Store.boolean_value_term h_a0 with ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩
          · ite_branch hbv_80
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v80, s35, hinv35, h_v80⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 dropping
            store_step with CtorSpec.eo__40purify.constant s35 hinv35 h64 as ⟨v81, s36, hinv36, h_v81⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 dropping
            store_step with CtorSpec.eo_str_2esubstr.constant s36 hinv36 h64 as ⟨v82, s37, hinv37, h_v82⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 dropping
            store_step with Store.apply_rep s37 v82 v24 _ _ hinv37 h64 h_v82 h_v24 (by ns_tac) (by ns_tac) as ⟨v83, s38, hinv38, h_v83⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 dropping h_v82 v82
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by rfl) hinv38 h64 as ⟨v84, s39, hinv39, h_v84⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v83 dropping
            store_step with Store.apply_rep s39 v83 v84 _ _ hinv39 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s40, hinv40, h_v85⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 dropping h_v83 h_v84 v83 v84
            store_step with CtorSpec.eo__2d.constant s40 hinv40 h64 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 dropping
            store_step with CtorSpec.eo_str_2elen.constant s41 hinv41 h64 as ⟨v87, s42, hinv42, h_v87⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v86 dropping
            store_step with Store.apply_rep s42 v87 v24 _ _ hinv42 h64 h_v87 h_v24 (by ns_tac) (by ns_tac) as ⟨v88, s43, hinv43, h_v88⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v86 dropping h_v87 v87
            store_step with Store.apply_rep s43 v86 v88 _ _ hinv43 h64 h_v86 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s44, hinv44, h_v89⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 dropping h_v86 h_v88 v86 v88
            store_step with CtorSpec.eo_str_2elen.constant s44 hinv44 h64 as ⟨v90, s45, hinv45, h_v90⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 dropping
            store_step with CtorSpec.eo_str_2esubstr.constant s45 hinv45 h64 as ⟨v91, s46, hinv46, h_v91⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v92, s47, hinv47, h_v92⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 dropping
            have h_ite_v99 := (show if_4_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_4_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s47
              rcases Store.boolean_value_term h_a0 with ⟨hx_93, hbv_93⟩ | ⟨hx_93, hbv_93⟩ | ⟨hx_93, hbv_93⟩
              · ite_branch hbv_93
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v93, s48, hinv48, h_v93⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v94, s49, hinv49, h_v94⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 h_v93 dropping
                step as ⟨e_v95, he_v95⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v95 (by rw [he_v95]; rfl) h_v94 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v95, s50, hinv50, h_v95⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 h_v93 dropping h_v94 he_v95 e_v95 v94
                step as ⟨e_v96, he_v96⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v96 (by rw [he_v96]; rfl) h_v93 h_v95 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v96, s51, hinv51, h_v96⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 dropping h_v93 h_v95 he_v96 e_v96 v93 v95
                ite_done hinv51 hG with (eo_ite_true_rep _ hx_93 h_v96)
              · ite_branch hbv_93
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v97, s48, hinv48, h_v97⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 dropping
                step as ⟨e_v98, he_v98⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v98 (by rw [he_v98]; rfl) h_v97 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v98, s49, hinv49, h_v98⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 dropping h_v97 he_v98 e_v98 v97
                ite_done hinv49 hG with (eo_ite_false_rep _ hx_93 h_v98)
              · ite_branch hbv_93
                ite_stuck hinv47 hG with hx_93)
            store_step with h_ite_v99 as ⟨v99, s48, hinv48, h_v99⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 dropping h_ite_v99
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by rfl) hinv48 h64 as ⟨v100, s49, hinv49, h_v100⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 h_v92 h_v99 dropping
            step as ⟨e_v101, he_v101⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v101 (by rw [he_v101]; rfl) h_v92 h_v99 h_v100 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v101, s50, hinv50, h_v101⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v91 dropping h_v100 h_v92 h_v99 he_v101 e_v101 v100 v92 v99
            store_step with Store.apply_mk_rep s50 v91 v101 _ _ hinv50 h64 h_v91 h_v101 as ⟨v102, s51, hinv51, h_v102⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 dropping h_v101 h_v91 v101 v91
            store_step with CtorSpec.eo__2d.constant s51 hinv51 h64 as ⟨v103, s52, hinv52, h_v103⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 dropping
            store_step with CtorSpec.eo_str_2elen.constant s52 hinv52 h64 as ⟨v104, s53, hinv53, h_v104⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s53 hinv53 h64 as ⟨v105, s54, hinv54, h_v105⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 dropping
            have h_ite_v112 := (show if_5_eo__24eo_5fprog_5fconcat_5fcprop s54 a0 v4 ⦃ r s' => s'.Inv ∧ s54.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_5_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s54
              rcases Store.boolean_value_term h_a0 with ⟨hx_106, hbv_106⟩ | ⟨hx_106, hbv_106⟩ | ⟨hx_106, hbv_106⟩
              · ite_branch hbv_106
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v106, s55, hinv55, h_v106⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s55 hinv55 h64 as ⟨v107, s56, hinv56, h_v107⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 h_v106 dropping
                step as ⟨e_v108, he_v108⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s56 e_v108 (by rw [he_v108]; rfl) h_v107 h_v4 hinv56 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v108, s57, hinv57, h_v108⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 h_v106 dropping h_v107 he_v108 e_v108 v107
                step as ⟨e_v109, he_v109⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s57 e_v109 (by rw [he_v109]; rfl) h_v106 h_v108 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v109, s58, hinv58, h_v109⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 dropping h_v106 h_v108 he_v109 e_v109 v106 v108
                ite_done hinv58 hG with (eo_ite_true_rep _ hx_106 h_v109)
              · ite_branch hbv_106
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s54 hinv54 h64 as ⟨v110, s55, hinv55, h_v110⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 dropping
                step as ⟨e_v111, he_v111⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s55 e_v111 (by rw [he_v111]; rfl) h_v110 h_v4 hinv55 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v111, s56, hinv56, h_v111⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 dropping h_v110 he_v111 e_v111 v110
                ite_done hinv56 hG with (eo_ite_false_rep _ hx_106 h_v111)
              · ite_branch hbv_106
                ite_stuck hinv54 hG with hx_106)
            store_step with h_ite_v112 as ⟨v112, s55, hinv55, h_v112⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 dropping h_ite_v112 hinv54 s54
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s55 0#u32 (0) (by rfl) hinv55 h64 as ⟨v113, s56, hinv56, h_v113⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 h_v105 h_v112 dropping hinv55 s55
            step as ⟨e_v114, he_v114⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s56 e_v114 (by rw [he_v114]; rfl) h_v105 h_v112 h_v113 hinv56 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v114, s57, hinv57, h_v114⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 h_v104 dropping h_v105 h_v112 h_v113 he_v114 hinv56 e_v114 s56 v105 v112 v113
            store_step with Store.apply_mk_rep s57 v104 v114 _ _ hinv57 h64 h_v104 h_v114 as ⟨v115, s58, hinv58, h_v115⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v80 h_v81 h_v85 h_v89 h_v90 h_v102 h_v103 dropping h_v104 h_v114 hinv57 s57 v104 v114
            tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_81 n ih s58 v103 v115 a0 v4 v7 v102 v90 v89 v85 v81 v80 v24 hinv58 h64 (hG.rem hrem) h_v103 h_v115 h_a0 h_v4 h_v7 h_v102 h_v90 h_v89 h_v85 h_v81 h_v80 h_v24 hn_a0 hn_v4 hn_v7 (by ns_tac) (by ns_tac) hn_v24 unfolding more_81_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v575, s158, hinv158, h_v575⟩ growing hG
            ite_done hinv158 hG with (eo_ite_true_rep _ hx_80 h_v575)
          · ite_branch hbv_80
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v576, s35, hinv35, h_v576⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 dropping
            store_step with CtorSpec.eo_str_2esubstr.constant s35 hinv35 h64 as ⟨v577, s36, hinv36, h_v577⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 dropping
            store_step with CtorSpec.eo_str_2e_2b_2b.constant s36 hinv36 h64 as ⟨v578, s37, hinv37, h_v578⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 dropping
            have h_ite_v585 := (show if_46_eo__24eo_5fprog_5fconcat_5fcprop s37 a0 v4 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_46_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s37
              rcases Store.boolean_value_term h_a0 with ⟨hx_579, hbv_579⟩ | ⟨hx_579, hbv_579⟩ | ⟨hx_579, hbv_579⟩
              · ite_branch hbv_579
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v579, s38, hinv38, h_v579⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s38 hinv38 h64 as ⟨v580, s39, hinv39, h_v580⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 h_v579 dropping
                step as ⟨e_v581, he_v581⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s39 e_v581 (by rw [he_v581]; rfl) h_v580 h_v4 hinv39 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v581, s40, hinv40, h_v581⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 h_v579 dropping h_v580 he_v581 e_v581 v580
                step as ⟨e_v582, he_v582⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s40 e_v582 (by rw [he_v582]; rfl) h_v579 h_v581 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v582, s41, hinv41, h_v582⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 dropping h_v579 h_v581 he_v582 e_v582 v579 v581
                ite_done hinv41 hG with (eo_ite_true_rep _ hx_579 h_v582)
              · ite_branch hbv_579
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v583, s38, hinv38, h_v583⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 dropping
                step as ⟨e_v584, he_v584⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s38 e_v584 (by rw [he_v584]; rfl) h_v583 h_v4 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v584, s39, hinv39, h_v584⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 dropping h_v583 he_v584 e_v584 v583
                ite_done hinv39 hG with (eo_ite_false_rep _ hx_579 h_v584)
              · ite_branch hbv_579
                ite_stuck hinv37 hG with hx_579)
            store_step with h_ite_v585 as ⟨v585, s38, hinv38, h_v585⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 dropping h_ite_v585
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by rfl) hinv38 h64 as ⟨v586, s39, hinv39, h_v586⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 h_v578 h_v585 dropping
            step as ⟨e_v587, he_v587⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s39 e_v587 (by rw [he_v587]; rfl) h_v578 h_v585 h_v586 hinv39 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v587, s40, hinv40, h_v587⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v577 dropping h_v578 h_v585 h_v586 he_v587 e_v587 v578 v585 v586
            store_step with Store.apply_mk_rep s40 v577 v587 _ _ hinv40 h64 h_v577 h_v587 as ⟨v588, s41, hinv41, h_v588⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 dropping h_v577 h_v587 hinv40 s40 v577 v587
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by rfl) hinv41 h64 as ⟨v589, s42, hinv42, h_v589⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v588 dropping hinv41 s41
            store_step with Store.apply_mk_rep s42 v588 v589 _ _ hinv42 h64 h_v588 h_v589 as ⟨v590, s43, hinv43, h_v590⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 dropping h_v588 h_v589 hinv42 s42 v588 v589
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by rfl) hinv43 h64 as ⟨v591, s44, hinv44, h_v591⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 dropping hinv43 s43
            have h_ite_v620 := (show if_49_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_49_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s44
              rcases Store.boolean_value_term h_a0 with ⟨hx_592, hbv_592⟩ | ⟨hx_592, hbv_592⟩ | ⟨hx_592, hbv_592⟩
              · ite_branch hbv_592
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v592, s45, hinv45, h_v592⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v593, s46, hinv46, h_v593⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v594, s47, hinv47, h_v594⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 dropping
                have h_ite_v601 := (show if_47_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_47_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s47
                  rcases Store.boolean_value_term h_a0 with ⟨hx_595, hbv_595⟩ | ⟨hx_595, hbv_595⟩ | ⟨hx_595, hbv_595⟩
                  · ite_branch hbv_595
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v595, s48, hinv48, h_v595⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 dropping
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v596, s49, hinv49, h_v596⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 h_v595 dropping
                    step as ⟨e_v597, he_v597⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v597 (by rw [he_v597]; rfl) h_v596 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v597, s50, hinv50, h_v597⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 h_v595 dropping h_v596 he_v597 e_v597 v596
                    step as ⟨e_v598, he_v598⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v598 (by rw [he_v598]; rfl) h_v595 h_v597 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v598, s51, hinv51, h_v598⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 dropping h_v595 h_v597 he_v598 e_v598 v595 v597
                    ite_done hinv51 hG with (eo_ite_true_rep _ hx_595 h_v598)
                  · ite_branch hbv_595
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v599, s48, hinv48, h_v599⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 dropping
                    step as ⟨e_v600, he_v600⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v600 (by rw [he_v600]; rfl) h_v599 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v600, s49, hinv49, h_v600⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 dropping h_v599 he_v600 e_v600 v599
                    ite_done hinv49 hG with (eo_ite_false_rep _ hx_595 h_v600)
                  · ite_branch hbv_595
                    ite_stuck hinv47 hG with hx_595)
                store_step with h_ite_v601 as ⟨v601, s48, hinv48, h_v601⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 dropping h_ite_v601
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by rfl) hinv48 h64 as ⟨v602, s49, hinv49, h_v602⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 h_v594 h_v601 dropping
                step as ⟨e_v603, he_v603⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v603 (by rw [he_v603]; rfl) h_v594 h_v601 h_v602 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v603, s50, hinv50, h_v603⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 h_v593 dropping h_v594 h_v601 h_v602 he_v603 e_v603 v594 v601 v602
                step as ⟨e_v604, he_v604⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v604 (by rw [he_v604]; rfl) h_v593 h_v603 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v604, s51, hinv51, h_v604⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 dropping h_v593 h_v603 he_v604 e_v604 v593 v603
                store_step with ih.eo__24str_5fflatten s51 v604 _ hinv51 h64 (hG.rem hrem) h_v604 as ⟨v605, s52, hinv52, h_v605⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v592 dropping h_v604 v604
                step as ⟨e_v606, he_v606⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v606 (by rw [he_v606]; rfl) h_v592 h_v605 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v606, s53, hinv53, h_v606⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping h_v592 h_v605 he_v606 hinv52 e_v606 s52 v592 v605
                ite_done hinv53 hG with (eo_ite_true_rep _ hx_592 h_v606)
              · ite_branch hbv_592
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s44 hinv44 h64 as ⟨v607, s45, hinv45, h_v607⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping
                store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v608, s46, hinv46, h_v608⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 dropping
                have h_ite_v615 := (show if_48_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_48_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s46
                  rcases Store.boolean_value_term h_a0 with ⟨hx_609, hbv_609⟩ | ⟨hx_609, hbv_609⟩ | ⟨hx_609, hbv_609⟩
                  · ite_branch hbv_609
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v609, s47, hinv47, h_v609⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 dropping
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s47 hinv47 h64 as ⟨v610, s48, hinv48, h_v610⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 h_v609 dropping
                    step as ⟨e_v611, he_v611⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v611 (by rw [he_v611]; rfl) h_v610 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v611, s49, hinv49, h_v611⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 h_v609 dropping h_v610 he_v611 e_v611 v610
                    step as ⟨e_v612, he_v612⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v612 (by rw [he_v612]; rfl) h_v609 h_v611 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v612, s50, hinv50, h_v612⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 dropping h_v609 h_v611 he_v612 e_v612 v609 v611
                    ite_done hinv50 hG with (eo_ite_true_rep _ hx_609 h_v612)
                  · ite_branch hbv_609
                    store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v613, s47, hinv47, h_v613⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 dropping
                    step as ⟨e_v614, he_v614⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v614 (by rw [he_v614]; rfl) h_v613 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v614, s48, hinv48, h_v614⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 dropping h_v613 he_v614 e_v614 v613
                    ite_done hinv48 hG with (eo_ite_false_rep _ hx_609 h_v614)
                  · ite_branch hbv_609
                    ite_stuck hinv46 hG with hx_609)
                store_step with h_ite_v615 as ⟨v615, s47, hinv47, h_v615⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 dropping h_ite_v615
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by rfl) hinv47 h64 as ⟨v616, s48, hinv48, h_v616⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 h_v608 h_v615 dropping hinv47 s47
                step as ⟨e_v617, he_v617⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s48 e_v617 (by rw [he_v617]; rfl) h_v608 h_v615 h_v616 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v617, s49, hinv49, h_v617⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 h_v607 dropping h_v608 h_v615 h_v616 he_v617 hinv48 e_v617 s48 v608 v615 v616
                step as ⟨e_v618, he_v618⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v618 (by rw [he_v618]; rfl) h_v607 h_v617 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v618, s50, hinv50, h_v618⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping h_v607 h_v617 he_v618 hinv49 e_v618 s49 v607 v617
                store_step with ih.eo__24str_5fflatten s50 v618 _ hinv50 h64 (hG.rem hrem) h_v618 as ⟨v619, s51, hinv51, h_v619⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping h_v618 hinv50 s50 v618
                ite_done hinv51 hG with (eo_ite_false_rep _ hx_592 h_v619)
              · ite_branch hbv_592
                ite_stuck hinv44 hG with hx_592)
            store_step with h_ite_v620 as ⟨v620, s45, hinv45, h_v620⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping h_ite_v620 hinv44 s44
            store_step with ih.eo__24str_5ftail s45 v620 _ hinv45 h64 (hG.rem hrem) h_v620 as ⟨v621, s46, hinv46, h_v621⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v79 h_v576 h_v590 h_v591 dropping h_v620 hinv45 s45 v620
            tail_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_more_74 n ih s46 a0 v7 v621 v591 v590 v576 v24 v4 hinv46 h64 (hG.rem hrem) h_a0 h_v7 h_v621 h_v591 h_v590 h_v576 h_v24 h_v4 hn_a0 hn_v7 (by ns_tac) hn_v24 hn_v4 unfolding more_74_eo__24eo_5fprog_5fconcat_5fcprop as ⟨v907, s118, hinv118, h_v907⟩ growing hG
            ite_done hinv118 hG with (eo_ite_false_rep _ hx_80 h_v907)
          · ite_branch hbv_80
            ite_stuck hinv34 hG with hx_80)
        store_step with h_ite_v908 as ⟨v908, s35, hinv35, h_v908⟩ growing hG carrying h_v79 dropping h_ite_v908 h_v24 h_v4 h_v7 hinv34 s34 v24 v4 v7
        store_step with Store.apply_mk_rep s35 v79 v908 _ _ hinv35 h64 h_v79 h_v908 as ⟨v909, s36, hinv36, h_v909⟩ growing hG carrying dropping h_v79 h_v908 hinv35 s35 v79 v908
        req_done hinv36 hG with h_v909 using hq_v77)
      store_step with h_req_v910 as ⟨v910, s37, hinv37, h_v910⟩ growing hG carrying dropping h_req_v910 h_v24 h_v4 h_v7 h_v77 hinv32 s32 v24 v4 v7 v77
      req_done hinv37 hG with h_v910 using hq_v66)
    store_step with h_req_v911 as ⟨v911, s38, hinv38, h_v911⟩ growing hG carrying dropping h_req_v911 h_v24 h_v4 h_v66 h_v67 h_v7 hinv28 s28 v24 v4 v66 v67 v7
    req_done hinv38 hG with h_v911 using hq_v39)
  store_step with h_req_v912 as ⟨v912, s39, hinv39, h_v912⟩ growing hG carrying dropping h_req_v912 h_v24 h_v39 h_v4 h_v40 h_v7 hinv13 s13 v24 v39 v4 v40 v7
  case_done hinv39 hG with h_v912 in EoCases.__eo_prog_concat_cprop.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7 hn_v12 hn_v13 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24

/-- logos's `__eo_prog_concat_cprop` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fconcat_5fcprop.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_concat_cprop x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_concat_cprop.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_concat_cprop
  unfold EoCases.__eo_prog_concat_cprop.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fconcat_5fcprop s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_concat_cprop x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fconcat_5fcprop.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fconcat_5fcprop
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fconcat_5fcprop_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_concat_cprop.case_0

theorem eo__24eo_5fprog_5fconcat_5fcprop_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fconcat_5fcprop.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fconcat_5fcprop
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fconcat_5fcprop s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_concat_cprop x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fconcat_5fcprop_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
