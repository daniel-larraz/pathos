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

set_option maxHeartbeats 48540000 in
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
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__3d.construct s e_v8 (by rw [he_v8]; exact empty_args) hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a2 h_v4 h_v6 h_v7 dropping h_a1 h_v1 h_v3 he_v8 e_v8 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v10, x_v10, h_v10⟩ else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v10 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_concat_cprop.case_0
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo_not.construct s1 e_v14 (by rw [he_v14]; exact empty_args) hinv1 h64 as ⟨v14, s2, hinv2, h_v14⟩ growing hG carrying h_a0 h_v4 h_v7 h_v12 h_v13 dropping h_a2 h_v10 h_v6 h_v8 he_v14 hinv1 e_v14 s1 v10 v6 v8
  pat_same v12 v14 with h_v12 h_v14 using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v13 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_concat_cprop.case_0
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__3d.construct s2 e_v21 (by rw [he_v21]; exact empty_args) hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v19 h_v20 dropping h_v12 h_v13 h_v14 h_v16 he_v21 hinv2 e_v21 s2 v12 v13 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_concat_cprop.case_0
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo_str_2elen.construct s3 e_v25 (by rw [he_v25]; exact empty_args) hinv3 h64 as ⟨v25, s4, hinv4, h_v25⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v23 h_v24 dropping h_v19 h_v20 h_v21 he_v25 hinv3 e_v25 s3 v19 v20 v21
  pat_same v23 v25 with h_v23 h_v25 using hinv4 else hinv4 hG in EoCases.__eo_prog_concat_cprop.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by scalar_tac) hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_v4 h_v7 h_v17 h_v24 dropping h_v23 h_v25 hinv4 s4 v23 v25
  pat_same v17 v26 with h_v17 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_concat_cprop.case_0
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s5 e_v27 (by rw [he_v27]; exact empty_args) hinv5 h64 as ⟨v27, s6, hinv6, h_v27⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v17 h_v26 he_v27 hinv5 e_v27 s5 v17 v26
  have h_ite_v34 := (show if_0_eo__24eo_5fprog_5fconcat_5fcprop s6 a0 v7 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_a0 with ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩
    · ite_branch hbv_28
      step as ⟨e_v28, he_v28⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v28 (by rw [he_v28]; exact empty_args) hinv6 h64 as ⟨v28, s7, hinv7, h_v28⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping he_v28 e_v28
      step as ⟨e_v29, he_v29⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s7 e_v29 (by rw [he_v29]; exact empty_args) hinv7 h64 as ⟨v29, s8, hinv8, h_v29⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping he_v29 e_v29
      step as ⟨e_v30, he_v30⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v30 (by rw [he_v30]; rfl) h_v29 h_v7 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v30, s9, hinv9, h_v30⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v28 dropping h_v29 he_v30 e_v30 v29
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s9 e_v31 (by rw [he_v31]; rfl) h_v28 h_v30 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v31, s10, hinv10, h_v31⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v28 h_v30 he_v31 e_v31 v28 v30
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_28 h_v31)
    · ite_branch hbv_28
      step as ⟨e_v32, he_v32⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s6 e_v32 (by rw [he_v32]; exact empty_args) hinv6 h64 as ⟨v32, s7, hinv7, h_v32⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping he_v32 e_v32
      step as ⟨e_v33, he_v33⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v33 (by rw [he_v33]; rfl) h_v32 h_v7 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v33, s8, hinv8, h_v33⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_v32 he_v33 e_v33 v32
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_28 h_v33)
    · ite_branch hbv_28
      ite_stuck hinv6 hG with hx_28)
  store_step with h_ite_v34 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 dropping h_ite_v34 hinv6 s6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by scalar_tac) hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v27 h_v34 dropping hinv7 s7
  step as ⟨e_v36, he_v36⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s8 e_v36 (by rw [he_v36]; rfl) h_v27 h_v34 h_v35 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v36, s9, hinv9, h_v36⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v27 h_v34 h_v35 he_v36 hinv8 e_v36 s8 v27 v34 v35
  have h_req_v1639 := (show requires_187_eo__24eo_5fprog_5fconcat_5fcprop s9 v36 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_187_eo__24eo_5fprog_5fconcat_5fcprop
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    req_same v36 v24 with h_v36 h_v24 using hinv9 hG
    req_stuck h_v36 as hq_v36 using hinv9 hG
    step as ⟨e_v37, he_v37⟩
    store_step with CtorSpec.eo__3d.construct s9 e_v37 (by rw [he_v37]; exact empty_args) hinv9 h64 as ⟨v37, s10, hinv10, h_v37⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v36 he_v37 hinv9 e_v37 s9 v36
    store_step with Store.apply_rep s10 v37 v24 _ _ hinv10 h64 h_v37 h_v24 (by ns_tac) (by ns_tac) as ⟨v38, s11, hinv11, h_v38⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 dropping h_v37 hinv10 s10 v37
    have h_ite_v1637 := (show if_186_eo__24eo_5fprog_5fconcat_5fcprop s11 a0 v24 a0 v4 v7 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_186_eo__24eo_5fprog_5fconcat_5fcprop
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s11
      rcases Store.boolean_value_term h_a0 with ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩ | ⟨hx_39, hbv_39⟩
      · ite_branch hbv_39
        step as ⟨e_v39, he_v39⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s11 e_v39 (by rw [he_v39]; exact empty_args) hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping he_v39 e_v39
        step as ⟨e_v40, he_v40⟩
        store_step with CtorSpec.eo__40purify.construct s12 e_v40 (by rw [he_v40]; exact empty_args) hinv12 h64 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 dropping he_v40 e_v40
        step as ⟨e_v41, he_v41⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s13 e_v41 (by rw [he_v41]; exact empty_args) hinv13 h64 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping he_v41 e_v41
        store_step with Store.apply_rep s14 v41 v24 _ _ hinv14 h64 h_v41 h_v24 (by ns_tac) (by ns_tac) as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping h_v41 v41
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v43, s16, hinv16, h_v43⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v42 dropping
        store_step with Store.apply_rep s16 v42 v43 _ _ hinv16 h64 h_v42 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping h_v42 h_v43 v42 v43
        step as ⟨e_v45, he_v45⟩
        store_step with CtorSpec.eo__2d.construct s17 e_v45 (by rw [he_v45]; exact empty_args) hinv17 h64 as ⟨v45, s18, hinv18, h_v45⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 dropping he_v45 e_v45
        step as ⟨e_v46, he_v46⟩
        store_step with CtorSpec.eo_str_2elen.construct s18 e_v46 (by rw [he_v46]; exact empty_args) hinv18 h64 as ⟨v46, s19, hinv19, h_v46⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v45 dropping he_v46 e_v46
        store_step with Store.apply_rep s19 v46 v24 _ _ hinv19 h64 h_v46 h_v24 (by ns_tac) (by ns_tac) as ⟨v47, s20, hinv20, h_v47⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v45 dropping h_v46 v46
        store_step with Store.apply_rep s20 v45 v47 _ _ hinv20 h64 h_v45 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s21, hinv21, h_v48⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 dropping h_v45 h_v47 v45 v47
        step as ⟨e_v49, he_v49⟩
        store_step with CtorSpec.eo_str_2elen.construct s21 e_v49 (by rw [he_v49]; exact empty_args) hinv21 h64 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 dropping he_v49 e_v49
        step as ⟨e_v50, he_v50⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s22 e_v50 (by rw [he_v50]; exact empty_args) hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 dropping he_v50 e_v50
        step as ⟨e_v51, he_v51⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v51 (by rw [he_v51]; exact empty_args) hinv23 h64 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping he_v51 e_v51
        have h_ite_v58 := (show if_1_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_1_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s24
          rcases Store.boolean_value_term h_a0 with ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩ | ⟨hx_52, hbv_52⟩
          · ite_branch hbv_52
            step as ⟨e_v52, he_v52⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v52 (by rw [he_v52]; exact empty_args) hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping he_v52 e_v52
            step as ⟨e_v53, he_v53⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v53 (by rw [he_v53]; exact empty_args) hinv25 h64 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v52 dropping he_v53 e_v53
            step as ⟨e_v54, he_v54⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v54 (by rw [he_v54]; rfl) h_v53 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v52 dropping h_v53 he_v54 e_v54 v53
            step as ⟨e_v55, he_v55⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v55 (by rw [he_v55]; rfl) h_v52 h_v54 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_v52 h_v54 he_v55 e_v55 v52 v54
            ite_done hinv28 hG with (eo_ite_true_rep _ hx_52 h_v55)
          · ite_branch hbv_52
            step as ⟨e_v56, he_v56⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v56 (by rw [he_v56]; exact empty_args) hinv24 h64 as ⟨v56, s25, hinv25, h_v56⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping he_v56 e_v56
            step as ⟨e_v57, he_v57⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v57 (by rw [he_v57]; rfl) h_v56 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s26, hinv26, h_v57⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_v56 he_v57 e_v57 v56
            ite_done hinv26 hG with (eo_ite_false_rep _ hx_52 h_v57)
          · ite_branch hbv_52
            ite_stuck hinv24 hG with hx_52)
        store_step with h_ite_v58 as ⟨v58, s25, hinv25, h_v58⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 dropping h_ite_v58
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v59, s26, hinv26, h_v59⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 h_v51 h_v58 dropping
        step as ⟨e_v60, he_v60⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v60 (by rw [he_v60]; rfl) h_v51 h_v58 h_v59 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v60, s27, hinv27, h_v60⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v50 dropping h_v51 h_v58 h_v59 he_v60 e_v60 v51 v58 v59
        store_step with Store.apply_mk_rep s27 v50 v60 _ _ hinv27 h64 h_v50 h_v60 as ⟨v61, s28, hinv28, h_v61⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v50 h_v60 v50 v60
        step as ⟨e_v62, he_v62⟩
        store_step with CtorSpec.eo__2d.construct s28 e_v62 (by rw [he_v62]; exact empty_args) hinv28 h64 as ⟨v62, s29, hinv29, h_v62⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping he_v62 e_v62
        step as ⟨e_v63, he_v63⟩
        store_step with CtorSpec.eo_str_2elen.construct s29 e_v63 (by rw [he_v63]; exact empty_args) hinv29 h64 as ⟨v63, s30, hinv30, h_v63⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping he_v63 e_v63
        step as ⟨e_v64, he_v64⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s30 e_v64 (by rw [he_v64]; exact empty_args) hinv30 h64 as ⟨v64, s31, hinv31, h_v64⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping he_v64 e_v64
        have h_ite_v71 := (show if_2_eo__24eo_5fprog_5fconcat_5fcprop s31 a0 v4 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_2_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s31
          rcases Store.boolean_value_term h_a0 with ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩ | ⟨hx_65, hbv_65⟩
          · ite_branch hbv_65
            step as ⟨e_v65, he_v65⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s31 e_v65 (by rw [he_v65]; exact empty_args) hinv31 h64 as ⟨v65, s32, hinv32, h_v65⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping he_v65 e_v65
            step as ⟨e_v66, he_v66⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s32 e_v66 (by rw [he_v66]; exact empty_args) hinv32 h64 as ⟨v66, s33, hinv33, h_v66⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v65 dropping he_v66 e_v66
            step as ⟨e_v67, he_v67⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s33 e_v67 (by rw [he_v67]; rfl) h_v66 h_v4 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v67, s34, hinv34, h_v67⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v65 dropping h_v66 he_v67 e_v67 v66
            step as ⟨e_v68, he_v68⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s34 e_v68 (by rw [he_v68]; rfl) h_v65 h_v67 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v68, s35, hinv35, h_v68⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_v65 h_v67 he_v68 e_v68 v65 v67
            ite_done hinv35 hG with (eo_ite_true_rep _ hx_65 h_v68)
          · ite_branch hbv_65
            step as ⟨e_v69, he_v69⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s31 e_v69 (by rw [he_v69]; exact empty_args) hinv31 h64 as ⟨v69, s32, hinv32, h_v69⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping he_v69 e_v69
            step as ⟨e_v70, he_v70⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s32 e_v70 (by rw [he_v70]; rfl) h_v69 h_v4 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v70, s33, hinv33, h_v70⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_v69 he_v70 e_v70 v69
            ite_done hinv33 hG with (eo_ite_false_rep _ hx_65 h_v70)
          · ite_branch hbv_65
            ite_stuck hinv31 hG with hx_65)
        store_step with h_ite_v71 as ⟨v71, s32, hinv32, h_v71⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 dropping h_ite_v71
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by scalar_tac) hinv32 h64 as ⟨v72, s33, hinv33, h_v72⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 h_v64 h_v71 dropping
        step as ⟨e_v73, he_v73⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s33 e_v73 (by rw [he_v73]; rfl) h_v64 h_v71 h_v72 hinv33 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v73, s34, hinv34, h_v73⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 h_v63 dropping h_v64 h_v71 h_v72 he_v73 e_v73 v64 v71 v72
        store_step with Store.apply_mk_rep s34 v63 v73 _ _ hinv34 h64 h_v63 h_v73 as ⟨v74, s35, hinv35, h_v74⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v62 dropping h_v63 h_v73 v63 v73
        store_step with Store.apply_mk_rep s35 v62 v74 _ _ hinv35 h64 h_v62 h_v74 as ⟨v75, s36, hinv36, h_v75⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v62 h_v74 v62 v74
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s36 1#u32 (1) (by scalar_tac) hinv36 h64 as ⟨v76, s37, hinv37, h_v76⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping
        have h_ite_v183 := (show if_15_eo__24eo_5fprog_5fconcat_5fcprop s37 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s37.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_15_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s37
          rcases Store.boolean_value_term h_a0 with ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩ | ⟨hx_77, hbv_77⟩
          · ite_branch hbv_77
            step as ⟨e_v77, he_v77⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s37 e_v77 (by rw [he_v77]; exact empty_args) hinv37 h64 as ⟨v77, s38, hinv38, h_v77⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping he_v77 e_v77
            step as ⟨e_v78, he_v78⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s38 e_v78 (by rw [he_v78]; exact empty_args) hinv38 h64 as ⟨v78, s39, hinv39, h_v78⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 dropping he_v78 e_v78
            have h_ite_v127 := (show if_8_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_8_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s39
              rcases Store.boolean_value_term h_a0 with ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩
              · ite_branch hbv_79
                step as ⟨e_v79, he_v79⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v79 (by rw [he_v79]; exact empty_args) hinv39 h64 as ⟨v79, s40, hinv40, h_v79⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping he_v79 e_v79
                have h_ite_v86 := (show if_3_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v4 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_3_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s40
                  rcases Store.boolean_value_term h_a0 with ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩ | ⟨hx_80, hbv_80⟩
                  · ite_branch hbv_80
                    step as ⟨e_v80, he_v80⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v80 (by rw [he_v80]; exact empty_args) hinv40 h64 as ⟨v80, s41, hinv41, h_v80⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 dropping he_v80 e_v80
                    step as ⟨e_v81, he_v81⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v81 (by rw [he_v81]; exact empty_args) hinv41 h64 as ⟨v81, s42, hinv42, h_v81⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 h_v80 dropping he_v81 e_v81
                    step as ⟨e_v82, he_v82⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v82 (by rw [he_v82]; rfl) h_v81 h_v4 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v82, s43, hinv43, h_v82⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 h_v80 dropping h_v81 he_v82 e_v82 v81
                    step as ⟨e_v83, he_v83⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v83 (by rw [he_v83]; rfl) h_v80 h_v82 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v83, s44, hinv44, h_v83⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 dropping h_v80 h_v82 he_v83 e_v83 v80 v82
                    ite_done hinv44 hG with (eo_ite_true_rep _ hx_80 h_v83)
                  · ite_branch hbv_80
                    step as ⟨e_v84, he_v84⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v84 (by rw [he_v84]; exact empty_args) hinv40 h64 as ⟨v84, s41, hinv41, h_v84⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 dropping he_v84 e_v84
                    step as ⟨e_v85, he_v85⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v85 (by rw [he_v85]; rfl) h_v84 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v85, s42, hinv42, h_v85⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 dropping h_v84 he_v85 e_v85 v84
                    ite_done hinv42 hG with (eo_ite_false_rep _ hx_80 h_v85)
                  · ite_branch hbv_80
                    ite_stuck hinv40 hG with hx_80)
                store_step with h_ite_v86 as ⟨v86, s41, hinv41, h_v86⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 dropping h_ite_v86
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by scalar_tac) hinv41 h64 as ⟨v87, s42, hinv42, h_v87⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v79 h_v86 dropping
                step as ⟨e_v88, he_v88⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v88 (by rw [he_v88]; rfl) h_v79 h_v86 h_v87 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v88, s43, hinv43, h_v88⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping h_v79 h_v86 h_v87 he_v88 e_v88 v79 v86 v87
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s43 0#u32 (0) (by scalar_tac) hinv43 h64 as ⟨v89, s44, hinv44, h_v89⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 dropping
                step as ⟨e_v90, he_v90⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v90 (by rw [he_v90]; exact empty_args) hinv44 h64 as ⟨v90, s45, hinv45, h_v90⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 dropping he_v90 e_v90
                have h_ite_v97 := (show if_4_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_4_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s45
                  rcases Store.boolean_value_term h_a0 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
                  · ite_branch hbv_91
                    step as ⟨e_v91, he_v91⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v91 (by rw [he_v91]; exact empty_args) hinv45 h64 as ⟨v91, s46, hinv46, h_v91⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 dropping he_v91 e_v91
                    step as ⟨e_v92, he_v92⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v92 (by rw [he_v92]; exact empty_args) hinv46 h64 as ⟨v92, s47, hinv47, h_v92⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 h_v91 dropping he_v92 e_v92
                    step as ⟨e_v93, he_v93⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v93 (by rw [he_v93]; rfl) h_v92 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v93, s48, hinv48, h_v93⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 h_v91 dropping h_v92 he_v93 e_v93 v92
                    step as ⟨e_v94, he_v94⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v94 (by rw [he_v94]; rfl) h_v91 h_v93 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v94, s49, hinv49, h_v94⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_v91 h_v93 he_v94 e_v94 v91 v93
                    ite_done hinv49 hG with (eo_ite_true_rep _ hx_91 h_v94)
                  · ite_branch hbv_91
                    step as ⟨e_v95, he_v95⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v95 (by rw [he_v95]; exact empty_args) hinv45 h64 as ⟨v95, s46, hinv46, h_v95⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 dropping he_v95 e_v95
                    step as ⟨e_v96, he_v96⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v96 (by rw [he_v96]; rfl) h_v95 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v96, s47, hinv47, h_v96⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_v95 he_v96 e_v96 v95
                    ite_done hinv47 hG with (eo_ite_false_rep _ hx_91 h_v96)
                  · ite_branch hbv_91
                    ite_stuck hinv45 hG with hx_91)
                store_step with h_ite_v97 as ⟨v97, s46, hinv46, h_v97⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 dropping h_ite_v97
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v98, s47, hinv47, h_v98⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v90 h_v97 dropping
                step as ⟨e_v99, he_v99⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v99 (by rw [he_v99]; rfl) h_v90 h_v97 h_v98 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v99, s48, hinv48, h_v99⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 dropping h_v90 h_v97 h_v98 he_v99 e_v99 v90 v97 v98
                step as ⟨e_v100, he_v100⟩
                store_step with Store.builtin_spec_len s48 e_v100 (by rw [he_v100]; rfl) h_v99 hinv48 h64 as ⟨v100, s49, hinv49, h_v100⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 dropping h_v99 he_v100 e_v100 v99
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s49 2#u32 (-2) (by scalar_tac) hinv49 h64 as ⟨v101, s50, hinv50, h_v101⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 h_v100 dropping
                step as ⟨e_v102, he_v102⟩
                store_step with Store.builtin_spec_add s50 e_v102 (by rw [he_v102]; rfl) h_v100 h_v101 hinv50 h64 as ⟨v102, s51, hinv51, h_v102⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v88 h_v89 dropping h_v100 h_v101 he_v102 e_v102 v100 v101
                step as ⟨e_v103, he_v103⟩
                store_step with Store.builtin_spec_extract s51 e_v103 (by rw [he_v103]; rfl) h_v88 h_v89 h_v102 hinv51 h64 as ⟨v103, s52, hinv52, h_v103⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping h_v102 h_v88 h_v89 he_v103 e_v103 v102 v88 v89
                ite_done hinv52 hG with (eo_ite_true_rep _ hx_79 h_v103)
              · ite_branch hbv_79
                step as ⟨e_v104, he_v104⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v104 (by rw [he_v104]; exact empty_args) hinv39 h64 as ⟨v104, s40, hinv40, h_v104⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping he_v104 e_v104
                have h_ite_v111 := (show if_5_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v4 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_5_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s40
                  rcases Store.boolean_value_term h_a0 with ⟨hx_105, hbv_105⟩ | ⟨hx_105, hbv_105⟩ | ⟨hx_105, hbv_105⟩
                  · ite_branch hbv_105
                    step as ⟨e_v105, he_v105⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v105 (by rw [he_v105]; exact empty_args) hinv40 h64 as ⟨v105, s41, hinv41, h_v105⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 dropping he_v105 e_v105
                    step as ⟨e_v106, he_v106⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v106 (by rw [he_v106]; exact empty_args) hinv41 h64 as ⟨v106, s42, hinv42, h_v106⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 h_v105 dropping he_v106 e_v106
                    step as ⟨e_v107, he_v107⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v107 (by rw [he_v107]; rfl) h_v106 h_v4 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v107, s43, hinv43, h_v107⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 h_v105 dropping h_v106 he_v107 e_v107 v106
                    step as ⟨e_v108, he_v108⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v108 (by rw [he_v108]; rfl) h_v105 h_v107 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v108, s44, hinv44, h_v108⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 dropping h_v105 h_v107 he_v108 e_v108 v105 v107
                    ite_done hinv44 hG with (eo_ite_true_rep _ hx_105 h_v108)
                  · ite_branch hbv_105
                    step as ⟨e_v109, he_v109⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v109 (by rw [he_v109]; exact empty_args) hinv40 h64 as ⟨v109, s41, hinv41, h_v109⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 dropping he_v109 e_v109
                    step as ⟨e_v110, he_v110⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v110 (by rw [he_v110]; rfl) h_v109 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v110, s42, hinv42, h_v110⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 dropping h_v109 he_v110 e_v110 v109
                    ite_done hinv42 hG with (eo_ite_false_rep _ hx_105 h_v110)
                  · ite_branch hbv_105
                    ite_stuck hinv40 hG with hx_105)
                store_step with h_ite_v111 as ⟨v111, s41, hinv41, h_v111⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 dropping h_ite_v111
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s41 0#u32 (0) (by scalar_tac) hinv41 h64 as ⟨v112, s42, hinv42, h_v112⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v104 h_v111 dropping
                step as ⟨e_v113, he_v113⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v113 (by rw [he_v113]; rfl) h_v104 h_v111 h_v112 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v113, s43, hinv43, h_v113⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping h_v104 h_v111 h_v112 he_v113 e_v113 v104 v111 v112
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by scalar_tac) hinv43 h64 as ⟨v114, s44, hinv44, h_v114⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 dropping
                step as ⟨e_v115, he_v115⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v115 (by rw [he_v115]; exact empty_args) hinv44 h64 as ⟨v115, s45, hinv45, h_v115⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 dropping he_v115 e_v115
                have h_ite_v122 := (show if_6_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_6_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s45
                  rcases Store.boolean_value_term h_a0 with ⟨hx_116, hbv_116⟩ | ⟨hx_116, hbv_116⟩ | ⟨hx_116, hbv_116⟩
                  · ite_branch hbv_116
                    step as ⟨e_v116, he_v116⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v116 (by rw [he_v116]; exact empty_args) hinv45 h64 as ⟨v116, s46, hinv46, h_v116⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 dropping he_v116 e_v116
                    step as ⟨e_v117, he_v117⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v117 (by rw [he_v117]; exact empty_args) hinv46 h64 as ⟨v117, s47, hinv47, h_v117⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 h_v116 dropping he_v117 e_v117
                    step as ⟨e_v118, he_v118⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v118 (by rw [he_v118]; rfl) h_v117 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v118, s48, hinv48, h_v118⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 h_v116 dropping h_v117 he_v118 e_v118 v117
                    step as ⟨e_v119, he_v119⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v119 (by rw [he_v119]; rfl) h_v116 h_v118 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v119, s49, hinv49, h_v119⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_v116 h_v118 he_v119 e_v119 v116 v118
                    ite_done hinv49 hG with (eo_ite_true_rep _ hx_116 h_v119)
                  · ite_branch hbv_116
                    step as ⟨e_v120, he_v120⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v120 (by rw [he_v120]; exact empty_args) hinv45 h64 as ⟨v120, s46, hinv46, h_v120⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 dropping he_v120 e_v120
                    step as ⟨e_v121, he_v121⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v121 (by rw [he_v121]; rfl) h_v120 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v121, s47, hinv47, h_v121⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_v120 he_v121 e_v121 v120
                    ite_done hinv47 hG with (eo_ite_false_rep _ hx_116 h_v121)
                  · ite_branch hbv_116
                    ite_stuck hinv45 hG with hx_116)
                store_step with h_ite_v122 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 dropping h_ite_v122
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 h_v115 h_v122 dropping
                step as ⟨e_v124, he_v124⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v124 (by rw [he_v124]; rfl) h_v115 h_v122 h_v123 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 dropping h_v115 h_v122 h_v123 he_v124 e_v124 v115 v122 v123
                step as ⟨e_v125, he_v125⟩
                store_step with Store.builtin_spec_len s48 e_v125 (by rw [he_v125]; rfl) h_v124 hinv48 h64 as ⟨v125, s49, hinv49, h_v125⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 h_v113 h_v114 dropping h_v124 he_v125 e_v125 v124
                step as ⟨e_v126, he_v126⟩
                store_step with Store.builtin_spec_extract s49 e_v126 (by rw [he_v126]; rfl) h_v113 h_v114 h_v125 hinv49 h64 as ⟨v126, s50, hinv50, h_v126⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping h_v113 h_v114 h_v125 he_v126 e_v126 v113 v114 v125
                ite_done hinv50 hG with (eo_ite_false_rep _ hx_79 h_v126)
              · ite_branch hbv_79
                ite_stuck hinv39 hG with hx_79)
            store_step with h_ite_v127 as ⟨v127, s40, hinv40, h_v127⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 h_v78 dropping h_ite_v127
            step as ⟨e_v128, he_v128⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v128 (by rw [he_v128]; rfl) h_v78 h_v127 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v128, s41, hinv41, h_v128⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 dropping h_v127 h_v78 he_v128 e_v128 v127 v78
            store_step with ih.eo__24str_5fflatten s41 v128 _ hinv41 h64 (hG.rem hrem) h_v128 as ⟨v129, s42, hinv42, h_v129⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v77 dropping h_v128 v128
            step as ⟨e_v130, he_v130⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v130 (by rw [he_v130]; rfl) h_v77 h_v129 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v130, s43, hinv43, h_v130⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v129 h_v77 he_v130 e_v130 v129 v77
            ite_done hinv43 hG with (eo_ite_true_rep _ hx_77 h_v130)
          · ite_branch hbv_77
            step as ⟨e_v131, he_v131⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s37 e_v131 (by rw [he_v131]; exact empty_args) hinv37 h64 as ⟨v131, s38, hinv38, h_v131⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping he_v131 e_v131
            have h_ite_v180 := (show if_14_eo__24eo_5fprog_5fconcat_5fcprop s38 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_14_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s38
              rcases Store.boolean_value_term h_a0 with ⟨hx_132, hbv_132⟩ | ⟨hx_132, hbv_132⟩ | ⟨hx_132, hbv_132⟩
              · ite_branch hbv_132
                step as ⟨e_v132, he_v132⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s38 e_v132 (by rw [he_v132]; exact empty_args) hinv38 h64 as ⟨v132, s39, hinv39, h_v132⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping he_v132 e_v132
                have h_ite_v139 := (show if_9_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_9_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s39
                  rcases Store.boolean_value_term h_a0 with ⟨hx_133, hbv_133⟩ | ⟨hx_133, hbv_133⟩ | ⟨hx_133, hbv_133⟩
                  · ite_branch hbv_133
                    step as ⟨e_v133, he_v133⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v133 (by rw [he_v133]; exact empty_args) hinv39 h64 as ⟨v133, s40, hinv40, h_v133⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 dropping he_v133 e_v133
                    step as ⟨e_v134, he_v134⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v134 (by rw [he_v134]; exact empty_args) hinv40 h64 as ⟨v134, s41, hinv41, h_v134⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 h_v133 dropping he_v134 e_v134
                    step as ⟨e_v135, he_v135⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v135 (by rw [he_v135]; rfl) h_v134 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v135, s42, hinv42, h_v135⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 h_v133 dropping h_v134 he_v135 e_v135 v134
                    step as ⟨e_v136, he_v136⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v136 (by rw [he_v136]; rfl) h_v133 h_v135 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v136, s43, hinv43, h_v136⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 dropping h_v133 h_v135 he_v136 e_v136 v133 v135
                    ite_done hinv43 hG with (eo_ite_true_rep _ hx_133 h_v136)
                  · ite_branch hbv_133
                    step as ⟨e_v137, he_v137⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v137 (by rw [he_v137]; exact empty_args) hinv39 h64 as ⟨v137, s40, hinv40, h_v137⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 dropping he_v137 e_v137
                    step as ⟨e_v138, he_v138⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v138 (by rw [he_v138]; rfl) h_v137 h_v4 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v138, s41, hinv41, h_v138⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 dropping h_v137 he_v138 e_v138 v137
                    ite_done hinv41 hG with (eo_ite_false_rep _ hx_133 h_v138)
                  · ite_branch hbv_133
                    ite_stuck hinv39 hG with hx_133)
                store_step with h_ite_v139 as ⟨v139, s40, hinv40, h_v139⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 dropping h_ite_v139
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v140, s41, hinv41, h_v140⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v132 h_v139 dropping
                step as ⟨e_v141, he_v141⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s41 e_v141 (by rw [he_v141]; rfl) h_v132 h_v139 h_v140 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v141, s42, hinv42, h_v141⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping h_v132 h_v139 h_v140 he_v141 e_v141 v132 v139 v140
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by scalar_tac) hinv42 h64 as ⟨v142, s43, hinv43, h_v142⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 dropping
                step as ⟨e_v143, he_v143⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v143 (by rw [he_v143]; exact empty_args) hinv43 h64 as ⟨v143, s44, hinv44, h_v143⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 dropping he_v143 e_v143
                have h_ite_v150 := (show if_10_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_10_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s44
                  rcases Store.boolean_value_term h_a0 with ⟨hx_144, hbv_144⟩ | ⟨hx_144, hbv_144⟩ | ⟨hx_144, hbv_144⟩
                  · ite_branch hbv_144
                    step as ⟨e_v144, he_v144⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v144 (by rw [he_v144]; exact empty_args) hinv44 h64 as ⟨v144, s45, hinv45, h_v144⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 dropping he_v144 e_v144
                    step as ⟨e_v145, he_v145⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v145 (by rw [he_v145]; exact empty_args) hinv45 h64 as ⟨v145, s46, hinv46, h_v145⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 h_v144 dropping he_v145 e_v145
                    step as ⟨e_v146, he_v146⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v146 (by rw [he_v146]; rfl) h_v145 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v146, s47, hinv47, h_v146⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 h_v144 dropping h_v145 he_v146 e_v146 v145
                    step as ⟨e_v147, he_v147⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v147 (by rw [he_v147]; rfl) h_v144 h_v146 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v147, s48, hinv48, h_v147⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 dropping h_v144 h_v146 he_v147 e_v147 v144 v146
                    ite_done hinv48 hG with (eo_ite_true_rep _ hx_144 h_v147)
                  · ite_branch hbv_144
                    step as ⟨e_v148, he_v148⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v148 (by rw [he_v148]; exact empty_args) hinv44 h64 as ⟨v148, s45, hinv45, h_v148⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 dropping he_v148 e_v148
                    step as ⟨e_v149, he_v149⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v149 (by rw [he_v149]; rfl) h_v148 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v149, s46, hinv46, h_v149⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 dropping h_v148 he_v149 e_v149 v148
                    ite_done hinv46 hG with (eo_ite_false_rep _ hx_144 h_v149)
                  · ite_branch hbv_144
                    ite_stuck hinv44 hG with hx_144)
                store_step with h_ite_v150 as ⟨v150, s45, hinv45, h_v150⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 dropping h_ite_v150
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v151, s46, hinv46, h_v151⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v143 h_v150 dropping
                step as ⟨e_v152, he_v152⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v152 (by rw [he_v152]; rfl) h_v143 h_v150 h_v151 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v152, s47, hinv47, h_v152⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 dropping h_v143 h_v150 h_v151 he_v152 e_v152 v143 v150 v151
                step as ⟨e_v153, he_v153⟩
                store_step with Store.builtin_spec_len s47 e_v153 (by rw [he_v153]; rfl) h_v152 hinv47 h64 as ⟨v153, s48, hinv48, h_v153⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 dropping h_v152 he_v153 e_v153 v152
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s48 2#u32 (-2) (by scalar_tac) hinv48 h64 as ⟨v154, s49, hinv49, h_v154⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 h_v153 dropping
                step as ⟨e_v155, he_v155⟩
                store_step with Store.builtin_spec_add s49 e_v155 (by rw [he_v155]; rfl) h_v153 h_v154 hinv49 h64 as ⟨v155, s50, hinv50, h_v155⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v141 h_v142 dropping h_v153 h_v154 he_v155 e_v155 v153 v154
                step as ⟨e_v156, he_v156⟩
                store_step with Store.builtin_spec_extract s50 e_v156 (by rw [he_v156]; rfl) h_v141 h_v142 h_v155 hinv50 h64 as ⟨v156, s51, hinv51, h_v156⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping h_v141 h_v142 h_v155 he_v156 e_v156 v141 v142 v155
                ite_done hinv51 hG with (eo_ite_true_rep _ hx_132 h_v156)
              · ite_branch hbv_132
                step as ⟨e_v157, he_v157⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s38 e_v157 (by rw [he_v157]; exact empty_args) hinv38 h64 as ⟨v157, s39, hinv39, h_v157⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping he_v157 e_v157
                have h_ite_v164 := (show if_11_eo__24eo_5fprog_5fconcat_5fcprop s39 a0 v4 ⦃ r s' => s'.Inv ∧ s39.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_11_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s39
                  rcases Store.boolean_value_term h_a0 with ⟨hx_158, hbv_158⟩ | ⟨hx_158, hbv_158⟩ | ⟨hx_158, hbv_158⟩
                  · ite_branch hbv_158
                    step as ⟨e_v158, he_v158⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v158 (by rw [he_v158]; exact empty_args) hinv39 h64 as ⟨v158, s40, hinv40, h_v158⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 dropping he_v158 e_v158
                    step as ⟨e_v159, he_v159⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v159 (by rw [he_v159]; exact empty_args) hinv40 h64 as ⟨v159, s41, hinv41, h_v159⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 h_v158 dropping he_v159 e_v159
                    step as ⟨e_v160, he_v160⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v160 (by rw [he_v160]; rfl) h_v159 h_v4 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s42, hinv42, h_v160⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 h_v158 dropping h_v159 he_v160 e_v160 v159
                    step as ⟨e_v161, he_v161⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s42 e_v161 (by rw [he_v161]; rfl) h_v158 h_v160 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v161, s43, hinv43, h_v161⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 dropping h_v158 h_v160 he_v161 e_v161 v158 v160
                    ite_done hinv43 hG with (eo_ite_true_rep _ hx_158 h_v161)
                  · ite_branch hbv_158
                    step as ⟨e_v162, he_v162⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v162 (by rw [he_v162]; exact empty_args) hinv39 h64 as ⟨v162, s40, hinv40, h_v162⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 dropping he_v162 e_v162
                    step as ⟨e_v163, he_v163⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s40 e_v163 (by rw [he_v163]; rfl) h_v162 h_v4 hinv40 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v163, s41, hinv41, h_v163⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 dropping h_v162 he_v163 e_v163 v162
                    ite_done hinv41 hG with (eo_ite_false_rep _ hx_158 h_v163)
                  · ite_branch hbv_158
                    ite_stuck hinv39 hG with hx_158)
                store_step with h_ite_v164 as ⟨v164, s40, hinv40, h_v164⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 dropping h_ite_v164
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s40 0#u32 (0) (by scalar_tac) hinv40 h64 as ⟨v165, s41, hinv41, h_v165⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v157 h_v164 dropping
                step as ⟨e_v166, he_v166⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s41 e_v166 (by rw [he_v166]; rfl) h_v157 h_v164 h_v165 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v166, s42, hinv42, h_v166⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping h_v157 h_v164 h_v165 he_v166 e_v166 v157 v164 v165
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s42 1#u32 (1) (by scalar_tac) hinv42 h64 as ⟨v167, s43, hinv43, h_v167⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 dropping
                step as ⟨e_v168, he_v168⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v168 (by rw [he_v168]; exact empty_args) hinv43 h64 as ⟨v168, s44, hinv44, h_v168⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 dropping he_v168 e_v168
                have h_ite_v175 := (show if_12_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_12_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s44
                  rcases Store.boolean_value_term h_a0 with ⟨hx_169, hbv_169⟩ | ⟨hx_169, hbv_169⟩ | ⟨hx_169, hbv_169⟩
                  · ite_branch hbv_169
                    step as ⟨e_v169, he_v169⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v169 (by rw [he_v169]; exact empty_args) hinv44 h64 as ⟨v169, s45, hinv45, h_v169⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 dropping he_v169 e_v169
                    step as ⟨e_v170, he_v170⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v170 (by rw [he_v170]; exact empty_args) hinv45 h64 as ⟨v170, s46, hinv46, h_v170⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 h_v169 dropping he_v170 e_v170
                    step as ⟨e_v171, he_v171⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v171 (by rw [he_v171]; rfl) h_v170 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v171, s47, hinv47, h_v171⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 h_v169 dropping h_v170 he_v171 e_v171 v170
                    step as ⟨e_v172, he_v172⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v172 (by rw [he_v172]; rfl) h_v169 h_v171 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v172, s48, hinv48, h_v172⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 dropping h_v169 h_v171 he_v172 e_v172 v169 v171
                    ite_done hinv48 hG with (eo_ite_true_rep _ hx_169 h_v172)
                  · ite_branch hbv_169
                    step as ⟨e_v173, he_v173⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v173 (by rw [he_v173]; exact empty_args) hinv44 h64 as ⟨v173, s45, hinv45, h_v173⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 dropping he_v173 e_v173
                    step as ⟨e_v174, he_v174⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v174 (by rw [he_v174]; rfl) h_v173 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v174, s46, hinv46, h_v174⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 dropping h_v173 he_v174 e_v174 v173
                    ite_done hinv46 hG with (eo_ite_false_rep _ hx_169 h_v174)
                  · ite_branch hbv_169
                    ite_stuck hinv44 hG with hx_169)
                store_step with h_ite_v175 as ⟨v175, s45, hinv45, h_v175⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 dropping h_ite_v175
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v176, s46, hinv46, h_v176⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 h_v168 h_v175 dropping
                step as ⟨e_v177, he_v177⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v177 (by rw [he_v177]; rfl) h_v168 h_v175 h_v176 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s47, hinv47, h_v177⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 dropping h_v168 h_v175 h_v176 he_v177 e_v177 v168 v175 v176
                step as ⟨e_v178, he_v178⟩
                store_step with Store.builtin_spec_len s47 e_v178 (by rw [he_v178]; rfl) h_v177 hinv47 h64 as ⟨v178, s48, hinv48, h_v178⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 h_v166 h_v167 dropping h_v177 he_v178 e_v178 v177
                step as ⟨e_v179, he_v179⟩
                store_step with Store.builtin_spec_extract s48 e_v179 (by rw [he_v179]; rfl) h_v166 h_v167 h_v178 hinv48 h64 as ⟨v179, s49, hinv49, h_v179⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping h_v166 h_v167 h_v178 he_v179 e_v179 v166 v167 v178
                ite_done hinv49 hG with (eo_ite_false_rep _ hx_132 h_v179)
              · ite_branch hbv_132
                ite_stuck hinv38 hG with hx_132)
            store_step with h_ite_v180 as ⟨v180, s39, hinv39, h_v180⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v131 dropping h_ite_v180
            step as ⟨e_v181, he_v181⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s39 e_v181 (by rw [he_v181]; rfl) h_v131 h_v180 hinv39 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v181, s40, hinv40, h_v181⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v131 h_v180 he_v181 e_v181 v131 v180
            store_step with ih.eo__24str_5fflatten s40 v181 _ hinv40 h64 (hG.rem hrem) h_v181 as ⟨v182, s41, hinv41, h_v182⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v181 v181
            ite_done hinv41 hG with (eo_ite_false_rep _ hx_77 h_v182)
          · ite_branch hbv_77
            ite_stuck hinv37 hG with hx_77)
        store_step with h_ite_v183 as ⟨v183, s38, hinv38, h_v183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_ite_v183
        have h_ite_v212 := (show if_18_eo__24eo_5fprog_5fconcat_5fcprop s38 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s38.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_18_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s38
          rcases Store.boolean_value_term h_a0 with ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩ | ⟨hx_184, hbv_184⟩
          · ite_branch hbv_184
            step as ⟨e_v184, he_v184⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s38 e_v184 (by rw [he_v184]; exact empty_args) hinv38 h64 as ⟨v184, s39, hinv39, h_v184⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping he_v184 e_v184
            step as ⟨e_v185, he_v185⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v185 (by rw [he_v185]; exact empty_args) hinv39 h64 as ⟨v185, s40, hinv40, h_v185⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping he_v185 e_v185
            step as ⟨e_v186, he_v186⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v186 (by rw [he_v186]; exact empty_args) hinv40 h64 as ⟨v186, s41, hinv41, h_v186⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 dropping he_v186 e_v186
            have h_ite_v193 := (show if_16_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 v7 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_16_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s41
              rcases Store.boolean_value_term h_a0 with ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩ | ⟨hx_187, hbv_187⟩
              · ite_branch hbv_187
                step as ⟨e_v187, he_v187⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v187 (by rw [he_v187]; exact empty_args) hinv41 h64 as ⟨v187, s42, hinv42, h_v187⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping he_v187 e_v187
                step as ⟨e_v188, he_v188⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v188 (by rw [he_v188]; exact empty_args) hinv42 h64 as ⟨v188, s43, hinv43, h_v188⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v187 dropping he_v188 e_v188
                step as ⟨e_v189, he_v189⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v189 (by rw [he_v189]; rfl) h_v188 h_v7 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v189, s44, hinv44, h_v189⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v187 dropping h_v188 he_v189 e_v189 v188
                step as ⟨e_v190, he_v190⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s44 e_v190 (by rw [he_v190]; rfl) h_v187 h_v189 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s45, hinv45, h_v190⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_v187 h_v189 he_v190 e_v190 v187 v189
                ite_done hinv45 hG with (eo_ite_true_rep _ hx_187 h_v190)
              · ite_branch hbv_187
                step as ⟨e_v191, he_v191⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v191 (by rw [he_v191]; exact empty_args) hinv41 h64 as ⟨v191, s42, hinv42, h_v191⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping he_v191 e_v191
                step as ⟨e_v192, he_v192⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v192 (by rw [he_v192]; rfl) h_v191 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v192, s43, hinv43, h_v192⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_v191 he_v192 e_v192 v191
                ite_done hinv43 hG with (eo_ite_false_rep _ hx_187 h_v192)
              · ite_branch hbv_187
                ite_stuck hinv41 hG with hx_187)
            store_step with h_ite_v193 as ⟨v193, s42, hinv42, h_v193⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 dropping h_ite_v193
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s42 1#u32 (1) (by scalar_tac) hinv42 h64 as ⟨v194, s43, hinv43, h_v194⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 h_v186 h_v193 dropping
            step as ⟨e_v195, he_v195⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s43 e_v195 (by rw [he_v195]; rfl) h_v186 h_v193 h_v194 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v195, s44, hinv44, h_v195⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 h_v185 dropping h_v186 h_v193 h_v194 he_v195 e_v195 v186 v193 v194
            step as ⟨e_v196, he_v196⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v196 (by rw [he_v196]; rfl) h_v185 h_v195 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v196, s45, hinv45, h_v196⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping h_v185 h_v195 he_v196 e_v196 v185 v195
            store_step with ih.eo__24str_5fflatten s45 v196 _ hinv45 h64 (hG.rem hrem) h_v196 as ⟨v197, s46, hinv46, h_v197⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v184 dropping h_v196 v196
            step as ⟨e_v198, he_v198⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v198 (by rw [he_v198]; rfl) h_v184 h_v197 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v198, s47, hinv47, h_v198⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v184 h_v197 he_v198 e_v198 v184 v197
            ite_done hinv47 hG with (eo_ite_true_rep _ hx_184 h_v198)
          · ite_branch hbv_184
            step as ⟨e_v199, he_v199⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s38 e_v199 (by rw [he_v199]; exact empty_args) hinv38 h64 as ⟨v199, s39, hinv39, h_v199⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping he_v199 e_v199
            step as ⟨e_v200, he_v200⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s39 e_v200 (by rw [he_v200]; exact empty_args) hinv39 h64 as ⟨v200, s40, hinv40, h_v200⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 dropping he_v200 e_v200
            have h_ite_v207 := (show if_17_eo__24eo_5fprog_5fconcat_5fcprop s40 a0 v7 ⦃ r s' => s'.Inv ∧ s40.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_17_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s40
              rcases Store.boolean_value_term h_a0 with ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩ | ⟨hx_201, hbv_201⟩
              · ite_branch hbv_201
                step as ⟨e_v201, he_v201⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v201 (by rw [he_v201]; exact empty_args) hinv40 h64 as ⟨v201, s41, hinv41, h_v201⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping he_v201 e_v201
                step as ⟨e_v202, he_v202⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v202 (by rw [he_v202]; exact empty_args) hinv41 h64 as ⟨v202, s42, hinv42, h_v202⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v201 dropping he_v202 e_v202
                step as ⟨e_v203, he_v203⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s42 e_v203 (by rw [he_v203]; rfl) h_v202 h_v7 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v203, s43, hinv43, h_v203⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v201 dropping h_v202 he_v203 e_v203 v202
                step as ⟨e_v204, he_v204⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s43 e_v204 (by rw [he_v204]; rfl) h_v201 h_v203 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v204, s44, hinv44, h_v204⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_v201 h_v203 he_v204 e_v204 v201 v203
                ite_done hinv44 hG with (eo_ite_true_rep _ hx_201 h_v204)
              · ite_branch hbv_201
                step as ⟨e_v205, he_v205⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s40 e_v205 (by rw [he_v205]; exact empty_args) hinv40 h64 as ⟨v205, s41, hinv41, h_v205⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping he_v205 e_v205
                step as ⟨e_v206, he_v206⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s41 e_v206 (by rw [he_v206]; rfl) h_v205 h_v7 hinv41 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v206, s42, hinv42, h_v206⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_v205 he_v206 e_v206 v205
                ite_done hinv42 hG with (eo_ite_false_rep _ hx_201 h_v206)
              · ite_branch hbv_201
                ite_stuck hinv40 hG with hx_201)
            store_step with h_ite_v207 as ⟨v207, s41, hinv41, h_v207⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 dropping h_ite_v207
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s41 1#u32 (1) (by scalar_tac) hinv41 h64 as ⟨v208, s42, hinv42, h_v208⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 h_v200 h_v207 dropping
            step as ⟨e_v209, he_v209⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s42 e_v209 (by rw [he_v209]; rfl) h_v200 h_v207 h_v208 hinv42 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v209, s43, hinv43, h_v209⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 h_v199 dropping h_v200 h_v207 h_v208 he_v209 e_v209 v200 v207 v208
            step as ⟨e_v210, he_v210⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v210 (by rw [he_v210]; rfl) h_v199 h_v209 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v210, s44, hinv44, h_v210⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v199 h_v209 he_v210 e_v210 v199 v209
            store_step with ih.eo__24str_5fflatten s44 v210 _ hinv44 h64 (hG.rem hrem) h_v210 as ⟨v211, s45, hinv45, h_v211⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_v210 v210
            ite_done hinv45 hG with (eo_ite_false_rep _ hx_184 h_v211)
          · ite_branch hbv_184
            ite_stuck hinv38 hG with hx_184)
        store_step with h_ite_v212 as ⟨v212, s39, hinv39, h_v212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 h_v183 dropping h_ite_v212
        store_step with ih.eo__24str_5foverlap_5frec s39 v183 v212 _ _ hinv39 h64 (hG.rem hrem) h_v183 h_v212 as ⟨v213, s40, hinv40, h_v213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 h_v76 dropping h_v183 h_v212 v183 v212
        step as ⟨e_v214, he_v214⟩
        store_step with Store.builtin_spec_add s40 e_v214 (by rw [he_v214]; rfl) h_v76 h_v213 hinv40 h64 as ⟨v214, s41, hinv41, h_v214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 h_v75 dropping h_v213 h_v76 he_v214 e_v214 v213 v76
        store_step with Store.apply_mk_rep s41 v75 v214 _ _ hinv41 h64 h_v75 h_v214 as ⟨v215, s42, hinv42, h_v215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v61 dropping h_v214 h_v75 v214 v75
        store_step with Store.apply_mk_rep s42 v61 v215 _ _ hinv42 h64 h_v61 h_v215 as ⟨v216, s43, hinv43, h_v216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v215 h_v61 v215 v61
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by scalar_tac) hinv43 h64 as ⟨v217, s44, hinv44, h_v217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping
        have h_ite_v324 := (show if_31_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_31_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s44
          rcases Store.boolean_value_term h_a0 with ⟨hx_218, hbv_218⟩ | ⟨hx_218, hbv_218⟩ | ⟨hx_218, hbv_218⟩
          · ite_branch hbv_218
            step as ⟨e_v218, he_v218⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v218 (by rw [he_v218]; exact empty_args) hinv44 h64 as ⟨v218, s45, hinv45, h_v218⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping he_v218 e_v218
            step as ⟨e_v219, he_v219⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v219 (by rw [he_v219]; exact empty_args) hinv45 h64 as ⟨v219, s46, hinv46, h_v219⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 dropping he_v219 e_v219
            have h_ite_v268 := (show if_24_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_24_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s46
              rcases Store.boolean_value_term h_a0 with ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩
              · ite_branch hbv_220
                step as ⟨e_v220, he_v220⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v220 (by rw [he_v220]; exact empty_args) hinv46 h64 as ⟨v220, s47, hinv47, h_v220⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping he_v220 e_v220
                have h_ite_v227 := (show if_19_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_19_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s47
                  rcases Store.boolean_value_term h_a0 with ⟨hx_221, hbv_221⟩ | ⟨hx_221, hbv_221⟩ | ⟨hx_221, hbv_221⟩
                  · ite_branch hbv_221
                    step as ⟨e_v221, he_v221⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v221 (by rw [he_v221]; exact empty_args) hinv47 h64 as ⟨v221, s48, hinv48, h_v221⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 dropping he_v221 e_v221
                    step as ⟨e_v222, he_v222⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v222 (by rw [he_v222]; exact empty_args) hinv48 h64 as ⟨v222, s49, hinv49, h_v222⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 h_v221 dropping he_v222 e_v222
                    step as ⟨e_v223, he_v223⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v223 (by rw [he_v223]; rfl) h_v222 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v223, s50, hinv50, h_v223⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 h_v221 dropping h_v222 he_v223 e_v223 v222
                    step as ⟨e_v224, he_v224⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v224 (by rw [he_v224]; rfl) h_v221 h_v223 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v224, s51, hinv51, h_v224⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 dropping h_v221 h_v223 he_v224 e_v224 v221 v223
                    ite_done hinv51 hG with (eo_ite_true_rep _ hx_221 h_v224)
                  · ite_branch hbv_221
                    step as ⟨e_v225, he_v225⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v225 (by rw [he_v225]; exact empty_args) hinv47 h64 as ⟨v225, s48, hinv48, h_v225⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 dropping he_v225 e_v225
                    step as ⟨e_v226, he_v226⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v226 (by rw [he_v226]; rfl) h_v225 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v226, s49, hinv49, h_v226⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 dropping h_v225 he_v226 e_v226 v225
                    ite_done hinv49 hG with (eo_ite_false_rep _ hx_221 h_v226)
                  · ite_branch hbv_221
                    ite_stuck hinv47 hG with hx_221)
                store_step with h_ite_v227 as ⟨v227, s48, hinv48, h_v227⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 dropping h_ite_v227
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by scalar_tac) hinv48 h64 as ⟨v228, s49, hinv49, h_v228⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v220 h_v227 dropping
                step as ⟨e_v229, he_v229⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v229 (by rw [he_v229]; rfl) h_v220 h_v227 h_v228 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v229, s50, hinv50, h_v229⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping h_v220 h_v227 h_v228 he_v229 e_v229 v220 v227 v228
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v230, s51, hinv51, h_v230⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 dropping
                step as ⟨e_v231, he_v231⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v231 (by rw [he_v231]; exact empty_args) hinv51 h64 as ⟨v231, s52, hinv52, h_v231⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 dropping he_v231 e_v231
                have h_ite_v238 := (show if_20_eo__24eo_5fprog_5fconcat_5fcprop s52 a0 v4 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_20_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s52
                  rcases Store.boolean_value_term h_a0 with ⟨hx_232, hbv_232⟩ | ⟨hx_232, hbv_232⟩ | ⟨hx_232, hbv_232⟩
                  · ite_branch hbv_232
                    step as ⟨e_v232, he_v232⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v232 (by rw [he_v232]; exact empty_args) hinv52 h64 as ⟨v232, s53, hinv53, h_v232⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 dropping he_v232 e_v232
                    step as ⟨e_v233, he_v233⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s53 e_v233 (by rw [he_v233]; exact empty_args) hinv53 h64 as ⟨v233, s54, hinv54, h_v233⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 h_v232 dropping he_v233 e_v233
                    step as ⟨e_v234, he_v234⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s54 e_v234 (by rw [he_v234]; rfl) h_v233 h_v4 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v234, s55, hinv55, h_v234⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 h_v232 dropping h_v233 he_v234 e_v234 v233
                    step as ⟨e_v235, he_v235⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s55 e_v235 (by rw [he_v235]; rfl) h_v232 h_v234 hinv55 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v235, s56, hinv56, h_v235⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_v232 h_v234 he_v235 e_v235 v232 v234
                    ite_done hinv56 hG with (eo_ite_true_rep _ hx_232 h_v235)
                  · ite_branch hbv_232
                    step as ⟨e_v236, he_v236⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v236 (by rw [he_v236]; exact empty_args) hinv52 h64 as ⟨v236, s53, hinv53, h_v236⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 dropping he_v236 e_v236
                    step as ⟨e_v237, he_v237⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v237 (by rw [he_v237]; rfl) h_v236 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v237, s54, hinv54, h_v237⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_v236 he_v237 e_v237 v236
                    ite_done hinv54 hG with (eo_ite_false_rep _ hx_232 h_v237)
                  · ite_branch hbv_232
                    ite_stuck hinv52 hG with hx_232)
                store_step with h_ite_v238 as ⟨v238, s53, hinv53, h_v238⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 dropping h_ite_v238
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s53 0#u32 (0) (by scalar_tac) hinv53 h64 as ⟨v239, s54, hinv54, h_v239⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v231 h_v238 dropping
                step as ⟨e_v240, he_v240⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s54 e_v240 (by rw [he_v240]; rfl) h_v231 h_v238 h_v239 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v240, s55, hinv55, h_v240⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 dropping h_v231 h_v238 h_v239 he_v240 e_v240 v231 v238 v239
                step as ⟨e_v241, he_v241⟩
                store_step with Store.builtin_spec_len s55 e_v241 (by rw [he_v241]; rfl) h_v240 hinv55 h64 as ⟨v241, s56, hinv56, h_v241⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 dropping h_v240 he_v241 e_v241 v240
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s56 2#u32 (-2) (by scalar_tac) hinv56 h64 as ⟨v242, s57, hinv57, h_v242⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 h_v241 dropping
                step as ⟨e_v243, he_v243⟩
                store_step with Store.builtin_spec_add s57 e_v243 (by rw [he_v243]; rfl) h_v241 h_v242 hinv57 h64 as ⟨v243, s58, hinv58, h_v243⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v229 h_v230 dropping h_v241 h_v242 he_v243 e_v243 v241 v242
                step as ⟨e_v244, he_v244⟩
                store_step with Store.builtin_spec_extract s58 e_v244 (by rw [he_v244]; rfl) h_v229 h_v230 h_v243 hinv58 h64 as ⟨v244, s59, hinv59, h_v244⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping h_v229 h_v230 h_v243 he_v244 e_v244 v229 v230 v243
                ite_done hinv59 hG with (eo_ite_true_rep _ hx_220 h_v244)
              · ite_branch hbv_220
                step as ⟨e_v245, he_v245⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v245 (by rw [he_v245]; exact empty_args) hinv46 h64 as ⟨v245, s47, hinv47, h_v245⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping he_v245 e_v245
                have h_ite_v252 := (show if_21_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v4 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_21_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s47
                  rcases Store.boolean_value_term h_a0 with ⟨hx_246, hbv_246⟩ | ⟨hx_246, hbv_246⟩ | ⟨hx_246, hbv_246⟩
                  · ite_branch hbv_246
                    step as ⟨e_v246, he_v246⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v246 (by rw [he_v246]; exact empty_args) hinv47 h64 as ⟨v246, s48, hinv48, h_v246⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 dropping he_v246 e_v246
                    step as ⟨e_v247, he_v247⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v247 (by rw [he_v247]; exact empty_args) hinv48 h64 as ⟨v247, s49, hinv49, h_v247⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 h_v246 dropping he_v247 e_v247
                    step as ⟨e_v248, he_v248⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v248 (by rw [he_v248]; rfl) h_v247 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v248, s50, hinv50, h_v248⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 h_v246 dropping h_v247 he_v248 e_v248 v247
                    step as ⟨e_v249, he_v249⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v249 (by rw [he_v249]; rfl) h_v246 h_v248 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v249, s51, hinv51, h_v249⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 dropping h_v246 h_v248 he_v249 e_v249 v246 v248
                    ite_done hinv51 hG with (eo_ite_true_rep _ hx_246 h_v249)
                  · ite_branch hbv_246
                    step as ⟨e_v250, he_v250⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v250 (by rw [he_v250]; exact empty_args) hinv47 h64 as ⟨v250, s48, hinv48, h_v250⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 dropping he_v250 e_v250
                    step as ⟨e_v251, he_v251⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v251 (by rw [he_v251]; rfl) h_v250 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v251, s49, hinv49, h_v251⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 dropping h_v250 he_v251 e_v251 v250
                    ite_done hinv49 hG with (eo_ite_false_rep _ hx_246 h_v251)
                  · ite_branch hbv_246
                    ite_stuck hinv47 hG with hx_246)
                store_step with h_ite_v252 as ⟨v252, s48, hinv48, h_v252⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 dropping h_ite_v252
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by scalar_tac) hinv48 h64 as ⟨v253, s49, hinv49, h_v253⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v245 h_v252 dropping
                step as ⟨e_v254, he_v254⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v254 (by rw [he_v254]; rfl) h_v245 h_v252 h_v253 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v254, s50, hinv50, h_v254⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping h_v245 h_v252 h_v253 he_v254 e_v254 v245 v252 v253
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s50 1#u32 (1) (by scalar_tac) hinv50 h64 as ⟨v255, s51, hinv51, h_v255⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 dropping
                step as ⟨e_v256, he_v256⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v256 (by rw [he_v256]; exact empty_args) hinv51 h64 as ⟨v256, s52, hinv52, h_v256⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 dropping he_v256 e_v256
                have h_ite_v263 := (show if_22_eo__24eo_5fprog_5fconcat_5fcprop s52 a0 v4 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_22_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s52
                  rcases Store.boolean_value_term h_a0 with ⟨hx_257, hbv_257⟩ | ⟨hx_257, hbv_257⟩ | ⟨hx_257, hbv_257⟩
                  · ite_branch hbv_257
                    step as ⟨e_v257, he_v257⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v257 (by rw [he_v257]; exact empty_args) hinv52 h64 as ⟨v257, s53, hinv53, h_v257⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 dropping he_v257 e_v257
                    step as ⟨e_v258, he_v258⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s53 e_v258 (by rw [he_v258]; exact empty_args) hinv53 h64 as ⟨v258, s54, hinv54, h_v258⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 h_v257 dropping he_v258 e_v258
                    step as ⟨e_v259, he_v259⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s54 e_v259 (by rw [he_v259]; rfl) h_v258 h_v4 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v259, s55, hinv55, h_v259⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 h_v257 dropping h_v258 he_v259 e_v259 v258
                    step as ⟨e_v260, he_v260⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s55 e_v260 (by rw [he_v260]; rfl) h_v257 h_v259 hinv55 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v260, s56, hinv56, h_v260⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_v257 h_v259 he_v260 e_v260 v257 v259
                    ite_done hinv56 hG with (eo_ite_true_rep _ hx_257 h_v260)
                  · ite_branch hbv_257
                    step as ⟨e_v261, he_v261⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v261 (by rw [he_v261]; exact empty_args) hinv52 h64 as ⟨v261, s53, hinv53, h_v261⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 dropping he_v261 e_v261
                    step as ⟨e_v262, he_v262⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v262 (by rw [he_v262]; rfl) h_v261 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v262, s54, hinv54, h_v262⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_v261 he_v262 e_v262 v261
                    ite_done hinv54 hG with (eo_ite_false_rep _ hx_257 h_v262)
                  · ite_branch hbv_257
                    ite_stuck hinv52 hG with hx_257)
                store_step with h_ite_v263 as ⟨v263, s53, hinv53, h_v263⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 dropping h_ite_v263
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s53 0#u32 (0) (by scalar_tac) hinv53 h64 as ⟨v264, s54, hinv54, h_v264⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 h_v256 h_v263 dropping
                step as ⟨e_v265, he_v265⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s54 e_v265 (by rw [he_v265]; rfl) h_v256 h_v263 h_v264 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v265, s55, hinv55, h_v265⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 dropping h_v256 h_v263 h_v264 he_v265 e_v265 v256 v263 v264
                step as ⟨e_v266, he_v266⟩
                store_step with Store.builtin_spec_len s55 e_v266 (by rw [he_v266]; rfl) h_v265 hinv55 h64 as ⟨v266, s56, hinv56, h_v266⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 h_v254 h_v255 dropping h_v265 he_v266 e_v266 v265
                step as ⟨e_v267, he_v267⟩
                store_step with Store.builtin_spec_extract s56 e_v267 (by rw [he_v267]; rfl) h_v254 h_v255 h_v266 hinv56 h64 as ⟨v267, s57, hinv57, h_v267⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping h_v254 h_v255 h_v266 he_v267 e_v267 v254 v255 v266
                ite_done hinv57 hG with (eo_ite_false_rep _ hx_220 h_v267)
              · ite_branch hbv_220
                ite_stuck hinv46 hG with hx_220)
            store_step with h_ite_v268 as ⟨v268, s47, hinv47, h_v268⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 h_v219 dropping h_ite_v268
            step as ⟨e_v269, he_v269⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v269 (by rw [he_v269]; rfl) h_v219 h_v268 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v269, s48, hinv48, h_v269⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 dropping h_v219 h_v268 he_v269 e_v269 v219 v268
            store_step with ih.eo__24str_5fflatten s48 v269 _ hinv48 h64 (hG.rem hrem) h_v269 as ⟨v270, s49, hinv49, h_v270⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v218 dropping h_v269 v269
            step as ⟨e_v271, he_v271⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v271 (by rw [he_v271]; rfl) h_v218 h_v270 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v271, s50, hinv50, h_v271⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v218 h_v270 he_v271 e_v271 v218 v270
            ite_done hinv50 hG with (eo_ite_true_rep _ hx_218 h_v271)
          · ite_branch hbv_218
            step as ⟨e_v272, he_v272⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v272 (by rw [he_v272]; exact empty_args) hinv44 h64 as ⟨v272, s45, hinv45, h_v272⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping he_v272 e_v272
            have h_ite_v321 := (show if_30_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_30_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s45
              rcases Store.boolean_value_term h_a0 with ⟨hx_273, hbv_273⟩ | ⟨hx_273, hbv_273⟩ | ⟨hx_273, hbv_273⟩
              · ite_branch hbv_273
                step as ⟨e_v273, he_v273⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v273 (by rw [he_v273]; exact empty_args) hinv45 h64 as ⟨v273, s46, hinv46, h_v273⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping he_v273 e_v273
                have h_ite_v280 := (show if_25_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_25_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s46
                  rcases Store.boolean_value_term h_a0 with ⟨hx_274, hbv_274⟩ | ⟨hx_274, hbv_274⟩ | ⟨hx_274, hbv_274⟩
                  · ite_branch hbv_274
                    step as ⟨e_v274, he_v274⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v274 (by rw [he_v274]; exact empty_args) hinv46 h64 as ⟨v274, s47, hinv47, h_v274⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 dropping he_v274 e_v274
                    step as ⟨e_v275, he_v275⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v275 (by rw [he_v275]; exact empty_args) hinv47 h64 as ⟨v275, s48, hinv48, h_v275⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 h_v274 dropping he_v275 e_v275
                    step as ⟨e_v276, he_v276⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v276 (by rw [he_v276]; rfl) h_v275 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v276, s49, hinv49, h_v276⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 h_v274 dropping h_v275 he_v276 e_v276 v275
                    step as ⟨e_v277, he_v277⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v277 (by rw [he_v277]; rfl) h_v274 h_v276 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v277, s50, hinv50, h_v277⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 dropping h_v274 h_v276 he_v277 e_v277 v274 v276
                    ite_done hinv50 hG with (eo_ite_true_rep _ hx_274 h_v277)
                  · ite_branch hbv_274
                    step as ⟨e_v278, he_v278⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v278 (by rw [he_v278]; exact empty_args) hinv46 h64 as ⟨v278, s47, hinv47, h_v278⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 dropping he_v278 e_v278
                    step as ⟨e_v279, he_v279⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v279 (by rw [he_v279]; rfl) h_v278 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v279, s48, hinv48, h_v279⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 dropping h_v278 he_v279 e_v279 v278
                    ite_done hinv48 hG with (eo_ite_false_rep _ hx_274 h_v279)
                  · ite_branch hbv_274
                    ite_stuck hinv46 hG with hx_274)
                store_step with h_ite_v280 as ⟨v280, s47, hinv47, h_v280⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 dropping h_ite_v280
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v281, s48, hinv48, h_v281⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v273 h_v280 dropping
                step as ⟨e_v282, he_v282⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s48 e_v282 (by rw [he_v282]; rfl) h_v273 h_v280 h_v281 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v282, s49, hinv49, h_v282⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping h_v273 h_v280 h_v281 he_v282 e_v282 v273 v280 v281
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v283, s50, hinv50, h_v283⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 dropping
                step as ⟨e_v284, he_v284⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v284 (by rw [he_v284]; exact empty_args) hinv50 h64 as ⟨v284, s51, hinv51, h_v284⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 dropping he_v284 e_v284
                have h_ite_v291 := (show if_26_eo__24eo_5fprog_5fconcat_5fcprop s51 a0 v4 ⦃ r s' => s'.Inv ∧ s51.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_26_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s51
                  rcases Store.boolean_value_term h_a0 with ⟨hx_285, hbv_285⟩ | ⟨hx_285, hbv_285⟩ | ⟨hx_285, hbv_285⟩
                  · ite_branch hbv_285
                    step as ⟨e_v285, he_v285⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v285 (by rw [he_v285]; exact empty_args) hinv51 h64 as ⟨v285, s52, hinv52, h_v285⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 dropping he_v285 e_v285
                    step as ⟨e_v286, he_v286⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v286 (by rw [he_v286]; exact empty_args) hinv52 h64 as ⟨v286, s53, hinv53, h_v286⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 h_v285 dropping he_v286 e_v286
                    step as ⟨e_v287, he_v287⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v287 (by rw [he_v287]; rfl) h_v286 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v287, s54, hinv54, h_v287⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 h_v285 dropping h_v286 he_v287 e_v287 v286
                    step as ⟨e_v288, he_v288⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v288 (by rw [he_v288]; rfl) h_v285 h_v287 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v288, s55, hinv55, h_v288⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 dropping h_v285 h_v287 he_v288 e_v288 v285 v287
                    ite_done hinv55 hG with (eo_ite_true_rep _ hx_285 h_v288)
                  · ite_branch hbv_285
                    step as ⟨e_v289, he_v289⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v289 (by rw [he_v289]; exact empty_args) hinv51 h64 as ⟨v289, s52, hinv52, h_v289⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 dropping he_v289 e_v289
                    step as ⟨e_v290, he_v290⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v290 (by rw [he_v290]; rfl) h_v289 h_v4 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v290, s53, hinv53, h_v290⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 dropping h_v289 he_v290 e_v290 v289
                    ite_done hinv53 hG with (eo_ite_false_rep _ hx_285 h_v290)
                  · ite_branch hbv_285
                    ite_stuck hinv51 hG with hx_285)
                store_step with h_ite_v291 as ⟨v291, s52, hinv52, h_v291⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 dropping h_ite_v291
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s52 0#u32 (0) (by scalar_tac) hinv52 h64 as ⟨v292, s53, hinv53, h_v292⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v284 h_v291 dropping
                step as ⟨e_v293, he_v293⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s53 e_v293 (by rw [he_v293]; rfl) h_v284 h_v291 h_v292 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v293, s54, hinv54, h_v293⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 dropping h_v284 h_v291 h_v292 he_v293 e_v293 v284 v291 v292
                step as ⟨e_v294, he_v294⟩
                store_step with Store.builtin_spec_len s54 e_v294 (by rw [he_v294]; rfl) h_v293 hinv54 h64 as ⟨v294, s55, hinv55, h_v294⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 dropping h_v293 he_v294 e_v294 v293
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s55 2#u32 (-2) (by scalar_tac) hinv55 h64 as ⟨v295, s56, hinv56, h_v295⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 h_v294 dropping
                step as ⟨e_v296, he_v296⟩
                store_step with Store.builtin_spec_add s56 e_v296 (by rw [he_v296]; rfl) h_v294 h_v295 hinv56 h64 as ⟨v296, s57, hinv57, h_v296⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v282 h_v283 dropping h_v294 h_v295 he_v296 e_v296 v294 v295
                step as ⟨e_v297, he_v297⟩
                store_step with Store.builtin_spec_extract s57 e_v297 (by rw [he_v297]; rfl) h_v282 h_v283 h_v296 hinv57 h64 as ⟨v297, s58, hinv58, h_v297⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping h_v282 h_v283 h_v296 he_v297 e_v297 v282 v283 v296
                ite_done hinv58 hG with (eo_ite_true_rep _ hx_273 h_v297)
              · ite_branch hbv_273
                step as ⟨e_v298, he_v298⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v298 (by rw [he_v298]; exact empty_args) hinv45 h64 as ⟨v298, s46, hinv46, h_v298⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping he_v298 e_v298
                have h_ite_v305 := (show if_27_eo__24eo_5fprog_5fconcat_5fcprop s46 a0 v4 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_27_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s46
                  rcases Store.boolean_value_term h_a0 with ⟨hx_299, hbv_299⟩ | ⟨hx_299, hbv_299⟩ | ⟨hx_299, hbv_299⟩
                  · ite_branch hbv_299
                    step as ⟨e_v299, he_v299⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v299 (by rw [he_v299]; exact empty_args) hinv46 h64 as ⟨v299, s47, hinv47, h_v299⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 dropping he_v299 e_v299
                    step as ⟨e_v300, he_v300⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v300 (by rw [he_v300]; exact empty_args) hinv47 h64 as ⟨v300, s48, hinv48, h_v300⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 h_v299 dropping he_v300 e_v300
                    step as ⟨e_v301, he_v301⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v301 (by rw [he_v301]; rfl) h_v300 h_v4 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v301, s49, hinv49, h_v301⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 h_v299 dropping h_v300 he_v301 e_v301 v300
                    step as ⟨e_v302, he_v302⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v302 (by rw [he_v302]; rfl) h_v299 h_v301 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v302, s50, hinv50, h_v302⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 dropping h_v299 h_v301 he_v302 e_v302 v299 v301
                    ite_done hinv50 hG with (eo_ite_true_rep _ hx_299 h_v302)
                  · ite_branch hbv_299
                    step as ⟨e_v303, he_v303⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v303 (by rw [he_v303]; exact empty_args) hinv46 h64 as ⟨v303, s47, hinv47, h_v303⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 dropping he_v303 e_v303
                    step as ⟨e_v304, he_v304⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v304 (by rw [he_v304]; rfl) h_v303 h_v4 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v304, s48, hinv48, h_v304⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 dropping h_v303 he_v304 e_v304 v303
                    ite_done hinv48 hG with (eo_ite_false_rep _ hx_299 h_v304)
                  · ite_branch hbv_299
                    ite_stuck hinv46 hG with hx_299)
                store_step with h_ite_v305 as ⟨v305, s47, hinv47, h_v305⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 dropping h_ite_v305
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v306, s48, hinv48, h_v306⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v298 h_v305 dropping
                step as ⟨e_v307, he_v307⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s48 e_v307 (by rw [he_v307]; rfl) h_v298 h_v305 h_v306 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v307, s49, hinv49, h_v307⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping h_v298 h_v305 h_v306 he_v307 e_v307 v298 v305 v306
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by scalar_tac) hinv49 h64 as ⟨v308, s50, hinv50, h_v308⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 dropping
                step as ⟨e_v309, he_v309⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v309 (by rw [he_v309]; exact empty_args) hinv50 h64 as ⟨v309, s51, hinv51, h_v309⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 dropping he_v309 e_v309
                have h_ite_v316 := (show if_28_eo__24eo_5fprog_5fconcat_5fcprop s51 a0 v4 ⦃ r s' => s'.Inv ∧ s51.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_28_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s51
                  rcases Store.boolean_value_term h_a0 with ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩ | ⟨hx_310, hbv_310⟩
                  · ite_branch hbv_310
                    step as ⟨e_v310, he_v310⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v310 (by rw [he_v310]; exact empty_args) hinv51 h64 as ⟨v310, s52, hinv52, h_v310⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 dropping he_v310 e_v310
                    step as ⟨e_v311, he_v311⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s52 e_v311 (by rw [he_v311]; exact empty_args) hinv52 h64 as ⟨v311, s53, hinv53, h_v311⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 h_v310 dropping he_v311 e_v311
                    step as ⟨e_v312, he_v312⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s53 e_v312 (by rw [he_v312]; rfl) h_v311 h_v4 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v312, s54, hinv54, h_v312⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 h_v310 dropping h_v311 he_v312 e_v312 v311
                    step as ⟨e_v313, he_v313⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v313 (by rw [he_v313]; rfl) h_v310 h_v312 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v313, s55, hinv55, h_v313⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 dropping h_v310 h_v312 he_v313 e_v313 v310 v312
                    ite_done hinv55 hG with (eo_ite_true_rep _ hx_310 h_v313)
                  · ite_branch hbv_310
                    step as ⟨e_v314, he_v314⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v314 (by rw [he_v314]; exact empty_args) hinv51 h64 as ⟨v314, s52, hinv52, h_v314⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 dropping he_v314 e_v314
                    step as ⟨e_v315, he_v315⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v315 (by rw [he_v315]; rfl) h_v314 h_v4 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v315, s53, hinv53, h_v315⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 dropping h_v314 he_v315 e_v315 v314
                    ite_done hinv53 hG with (eo_ite_false_rep _ hx_310 h_v315)
                  · ite_branch hbv_310
                    ite_stuck hinv51 hG with hx_310)
                store_step with h_ite_v316 as ⟨v316, s52, hinv52, h_v316⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 dropping h_ite_v316
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s52 0#u32 (0) (by scalar_tac) hinv52 h64 as ⟨v317, s53, hinv53, h_v317⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 h_v309 h_v316 dropping
                step as ⟨e_v318, he_v318⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s53 e_v318 (by rw [he_v318]; rfl) h_v309 h_v316 h_v317 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v318, s54, hinv54, h_v318⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 dropping h_v309 h_v316 h_v317 he_v318 e_v318 v309 v316 v317
                step as ⟨e_v319, he_v319⟩
                store_step with Store.builtin_spec_len s54 e_v319 (by rw [he_v319]; rfl) h_v318 hinv54 h64 as ⟨v319, s55, hinv55, h_v319⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 h_v307 h_v308 dropping h_v318 he_v319 e_v319 v318
                step as ⟨e_v320, he_v320⟩
                store_step with Store.builtin_spec_extract s55 e_v320 (by rw [he_v320]; rfl) h_v307 h_v308 h_v319 hinv55 h64 as ⟨v320, s56, hinv56, h_v320⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping h_v307 h_v308 h_v319 he_v320 e_v320 v307 v308 v319
                ite_done hinv56 hG with (eo_ite_false_rep _ hx_273 h_v320)
              · ite_branch hbv_273
                ite_stuck hinv45 hG with hx_273)
            store_step with h_ite_v321 as ⟨v321, s46, hinv46, h_v321⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v272 dropping h_ite_v321
            step as ⟨e_v322, he_v322⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v322 (by rw [he_v322]; rfl) h_v272 h_v321 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v322, s47, hinv47, h_v322⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v272 h_v321 he_v322 e_v322 v272 v321
            store_step with ih.eo__24str_5fflatten s47 v322 _ hinv47 h64 (hG.rem hrem) h_v322 as ⟨v323, s48, hinv48, h_v323⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v322 v322
            ite_done hinv48 hG with (eo_ite_false_rep _ hx_218 h_v323)
          · ite_branch hbv_218
            ite_stuck hinv44 hG with hx_218)
        store_step with h_ite_v324 as ⟨v324, s45, hinv45, h_v324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_ite_v324
        have h_ite_v353 := (show if_34_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_34_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s45
          rcases Store.boolean_value_term h_a0 with ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩ | ⟨hx_325, hbv_325⟩
          · ite_branch hbv_325
            step as ⟨e_v325, he_v325⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v325 (by rw [he_v325]; exact empty_args) hinv45 h64 as ⟨v325, s46, hinv46, h_v325⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping he_v325 e_v325
            step as ⟨e_v326, he_v326⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v326 (by rw [he_v326]; exact empty_args) hinv46 h64 as ⟨v326, s47, hinv47, h_v326⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping he_v326 e_v326
            step as ⟨e_v327, he_v327⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v327 (by rw [he_v327]; exact empty_args) hinv47 h64 as ⟨v327, s48, hinv48, h_v327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 dropping he_v327 e_v327
            have h_ite_v334 := (show if_32_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v7 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_32_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s48
              rcases Store.boolean_value_term h_a0 with ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩ | ⟨hx_328, hbv_328⟩
              · ite_branch hbv_328
                step as ⟨e_v328, he_v328⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v328 (by rw [he_v328]; exact empty_args) hinv48 h64 as ⟨v328, s49, hinv49, h_v328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping he_v328 e_v328
                step as ⟨e_v329, he_v329⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v329 (by rw [he_v329]; exact empty_args) hinv49 h64 as ⟨v329, s50, hinv50, h_v329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v328 dropping he_v329 e_v329
                step as ⟨e_v330, he_v330⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v330 (by rw [he_v330]; rfl) h_v329 h_v7 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v330, s51, hinv51, h_v330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v328 dropping h_v329 he_v330 e_v330 v329
                step as ⟨e_v331, he_v331⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v331 (by rw [he_v331]; rfl) h_v328 h_v330 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v331, s52, hinv52, h_v331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_v328 h_v330 he_v331 e_v331 v328 v330
                ite_done hinv52 hG with (eo_ite_true_rep _ hx_328 h_v331)
              · ite_branch hbv_328
                step as ⟨e_v332, he_v332⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v332 (by rw [he_v332]; exact empty_args) hinv48 h64 as ⟨v332, s49, hinv49, h_v332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping he_v332 e_v332
                step as ⟨e_v333, he_v333⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v333 (by rw [he_v333]; rfl) h_v332 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v333, s50, hinv50, h_v333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_v332 he_v333 e_v333 v332
                ite_done hinv50 hG with (eo_ite_false_rep _ hx_328 h_v333)
              · ite_branch hbv_328
                ite_stuck hinv48 hG with hx_328)
            store_step with h_ite_v334 as ⟨v334, s49, hinv49, h_v334⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 dropping h_ite_v334
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s49 1#u32 (1) (by scalar_tac) hinv49 h64 as ⟨v335, s50, hinv50, h_v335⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 h_v327 h_v334 dropping
            step as ⟨e_v336, he_v336⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v336 (by rw [he_v336]; rfl) h_v327 h_v334 h_v335 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v336, s51, hinv51, h_v336⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 h_v326 dropping h_v327 h_v334 h_v335 he_v336 e_v336 v327 v334 v335
            step as ⟨e_v337, he_v337⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v337 (by rw [he_v337]; rfl) h_v326 h_v336 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v337, s52, hinv52, h_v337⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping h_v326 h_v336 he_v337 e_v337 v326 v336
            store_step with ih.eo__24str_5fflatten s52 v337 _ hinv52 h64 (hG.rem hrem) h_v337 as ⟨v338, s53, hinv53, h_v338⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v325 dropping h_v337 v337
            step as ⟨e_v339, he_v339⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v339 (by rw [he_v339]; rfl) h_v325 h_v338 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v339, s54, hinv54, h_v339⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v325 h_v338 he_v339 e_v339 v325 v338
            ite_done hinv54 hG with (eo_ite_true_rep _ hx_325 h_v339)
          · ite_branch hbv_325
            step as ⟨e_v340, he_v340⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v340 (by rw [he_v340]; exact empty_args) hinv45 h64 as ⟨v340, s46, hinv46, h_v340⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping he_v340 e_v340
            step as ⟨e_v341, he_v341⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v341 (by rw [he_v341]; exact empty_args) hinv46 h64 as ⟨v341, s47, hinv47, h_v341⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 dropping he_v341 e_v341
            have h_ite_v348 := (show if_33_eo__24eo_5fprog_5fconcat_5fcprop s47 a0 v7 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_33_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s47
              rcases Store.boolean_value_term h_a0 with ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩ | ⟨hx_342, hbv_342⟩
              · ite_branch hbv_342
                step as ⟨e_v342, he_v342⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v342 (by rw [he_v342]; exact empty_args) hinv47 h64 as ⟨v342, s48, hinv48, h_v342⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping he_v342 e_v342
                step as ⟨e_v343, he_v343⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v343 (by rw [he_v343]; exact empty_args) hinv48 h64 as ⟨v343, s49, hinv49, h_v343⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v342 dropping he_v343 e_v343
                step as ⟨e_v344, he_v344⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v344 (by rw [he_v344]; rfl) h_v343 h_v7 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v344, s50, hinv50, h_v344⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v342 dropping h_v343 he_v344 e_v344 v343
                step as ⟨e_v345, he_v345⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v345 (by rw [he_v345]; rfl) h_v342 h_v344 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v345, s51, hinv51, h_v345⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_v342 h_v344 he_v345 e_v345 v342 v344
                ite_done hinv51 hG with (eo_ite_true_rep _ hx_342 h_v345)
              · ite_branch hbv_342
                step as ⟨e_v346, he_v346⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v346 (by rw [he_v346]; exact empty_args) hinv47 h64 as ⟨v346, s48, hinv48, h_v346⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping he_v346 e_v346
                step as ⟨e_v347, he_v347⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v347 (by rw [he_v347]; rfl) h_v346 h_v7 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v347, s49, hinv49, h_v347⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_v346 he_v347 e_v347 v346
                ite_done hinv49 hG with (eo_ite_false_rep _ hx_342 h_v347)
              · ite_branch hbv_342
                ite_stuck hinv47 hG with hx_342)
            store_step with h_ite_v348 as ⟨v348, s48, hinv48, h_v348⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 dropping h_ite_v348
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s48 1#u32 (1) (by scalar_tac) hinv48 h64 as ⟨v349, s49, hinv49, h_v349⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 h_v341 h_v348 dropping
            step as ⟨e_v350, he_v350⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s49 e_v350 (by rw [he_v350]; rfl) h_v341 h_v348 h_v349 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v350, s50, hinv50, h_v350⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 h_v340 dropping h_v341 h_v348 h_v349 he_v350 e_v350 v341 v348 v349
            step as ⟨e_v351, he_v351⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v351 (by rw [he_v351]; rfl) h_v340 h_v350 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v351, s51, hinv51, h_v351⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v340 h_v350 he_v351 e_v351 v340 v350
            store_step with ih.eo__24str_5fflatten s51 v351 _ hinv51 h64 (hG.rem hrem) h_v351 as ⟨v352, s52, hinv52, h_v352⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_v351 v351
            ite_done hinv52 hG with (eo_ite_false_rep _ hx_325 h_v352)
          · ite_branch hbv_325
            ite_stuck hinv45 hG with hx_325)
        store_step with h_ite_v353 as ⟨v353, s46, hinv46, h_v353⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 h_v324 dropping h_ite_v353
        store_step with ih.eo__24str_5foverlap_5frec s46 v324 v353 _ _ hinv46 h64 (hG.rem hrem) h_v324 h_v353 as ⟨v354, s47, hinv47, h_v354⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 h_v217 dropping h_v324 h_v353 v324 v353
        step as ⟨e_v355, he_v355⟩
        store_step with Store.builtin_spec_add s47 e_v355 (by rw [he_v355]; rfl) h_v217 h_v354 hinv47 h64 as ⟨v355, s48, hinv48, h_v355⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 h_v216 dropping h_v217 h_v354 he_v355 e_v355 v217 v354
        store_step with Store.apply_mk_rep s48 v216 v355 _ _ hinv48 h64 h_v216 h_v355 as ⟨v356, s49, hinv49, h_v356⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 h_v49 dropping h_v216 h_v355 v216 v355
        store_step with Store.apply_mk_rep s49 v49 v356 _ _ hinv49 h64 h_v49 h_v356 as ⟨v357, s50, hinv50, h_v357⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 h_v48 dropping h_v356 h_v49 v356 v49
        store_step with Store.apply_mk_rep s50 v48 v357 _ _ hinv50 h64 h_v48 h_v357 as ⟨v358, s51, hinv51, h_v358⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 h_v44 dropping h_v357 h_v48 v357 v48
        store_step with Store.apply_mk_rep s51 v44 v358 _ _ hinv51 h64 h_v44 h_v358 as ⟨v359, s52, hinv52, h_v359⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 h_v40 dropping h_v358 h_v44 v358 v44
        store_step with Store.apply_mk_rep s52 v40 v359 _ _ hinv52 h64 h_v40 h_v359 as ⟨v360, s53, hinv53, h_v360⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v39 dropping h_v359 h_v40 v359 v40
        store_step with Store.apply_mk_rep s53 v39 v360 _ _ hinv53 h64 h_v39 h_v360 as ⟨v361, s54, hinv54, h_v361⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping h_v360 h_v39 v360 v39
        step as ⟨e_v362, he_v362⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s54 e_v362 (by rw [he_v362]; exact empty_args) hinv54 h64 as ⟨v362, s55, hinv55, h_v362⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 dropping he_v362 e_v362
        step as ⟨e_v363, he_v363⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s55 e_v363 (by rw [he_v363]; exact empty_args) hinv55 h64 as ⟨v363, s56, hinv56, h_v363⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 dropping he_v363 e_v363
        step as ⟨e_v364, he_v364⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s56 e_v364 (by rw [he_v364]; exact empty_args) hinv56 h64 as ⟨v364, s57, hinv57, h_v364⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 dropping he_v364 e_v364
        have h_ite_v371 := (show if_35_eo__24eo_5fprog_5fconcat_5fcprop s57 a0 v4 ⦃ r s' => s'.Inv ∧ s57.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_35_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s57
          rcases Store.boolean_value_term h_a0 with ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩ | ⟨hx_365, hbv_365⟩
          · ite_branch hbv_365
            step as ⟨e_v365, he_v365⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s57 e_v365 (by rw [he_v365]; exact empty_args) hinv57 h64 as ⟨v365, s58, hinv58, h_v365⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 dropping he_v365 e_v365
            step as ⟨e_v366, he_v366⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s58 e_v366 (by rw [he_v366]; exact empty_args) hinv58 h64 as ⟨v366, s59, hinv59, h_v366⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 h_v365 dropping he_v366 e_v366
            step as ⟨e_v367, he_v367⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v367 (by rw [he_v367]; rfl) h_v366 h_v4 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v367, s60, hinv60, h_v367⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 h_v365 dropping h_v366 he_v367 e_v367 v366
            step as ⟨e_v368, he_v368⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v368 (by rw [he_v368]; rfl) h_v365 h_v367 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v368, s61, hinv61, h_v368⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 dropping h_v365 h_v367 he_v368 e_v368 v365 v367
            ite_done hinv61 hG with (eo_ite_true_rep _ hx_365 h_v368)
          · ite_branch hbv_365
            step as ⟨e_v369, he_v369⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s57 e_v369 (by rw [he_v369]; exact empty_args) hinv57 h64 as ⟨v369, s58, hinv58, h_v369⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 dropping he_v369 e_v369
            step as ⟨e_v370, he_v370⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v370 (by rw [he_v370]; rfl) h_v369 h_v4 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v370, s59, hinv59, h_v370⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 dropping h_v369 he_v370 e_v370 v369
            ite_done hinv59 hG with (eo_ite_false_rep _ hx_365 h_v370)
          · ite_branch hbv_365
            ite_stuck hinv57 hG with hx_365)
        store_step with h_ite_v371 as ⟨v371, s58, hinv58, h_v371⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 dropping h_ite_v371
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by scalar_tac) hinv58 h64 as ⟨v372, s59, hinv59, h_v372⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 h_v364 h_v371 dropping
        step as ⟨e_v373, he_v373⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s59 e_v373 (by rw [he_v373]; rfl) h_v364 h_v371 h_v372 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v373, s60, hinv60, h_v373⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v363 dropping h_v364 h_v371 h_v372 he_v373 e_v373 v364 v371 v372
        store_step with Store.apply_mk_rep s60 v363 v373 _ _ hinv60 h64 h_v363 h_v373 as ⟨v374, s61, hinv61, h_v374⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 dropping h_v363 h_v373 v363 v373
        step as ⟨e_v375, he_v375⟩
        store_step with CtorSpec.eo__2d.construct s61 e_v375 (by rw [he_v375]; exact empty_args) hinv61 h64 as ⟨v375, s62, hinv62, h_v375⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 dropping he_v375 e_v375
        step as ⟨e_v376, he_v376⟩
        store_step with CtorSpec.eo_str_2elen.construct s62 e_v376 (by rw [he_v376]; exact empty_args) hinv62 h64 as ⟨v376, s63, hinv63, h_v376⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 dropping he_v376 e_v376
        step as ⟨e_v377, he_v377⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v377 (by rw [he_v377]; exact empty_args) hinv63 h64 as ⟨v377, s64, hinv64, h_v377⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 dropping he_v377 e_v377
        have h_ite_v384 := (show if_36_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_36_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s64
          rcases Store.boolean_value_term h_a0 with ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩ | ⟨hx_378, hbv_378⟩
          · ite_branch hbv_378
            step as ⟨e_v378, he_v378⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v378 (by rw [he_v378]; exact empty_args) hinv64 h64 as ⟨v378, s65, hinv65, h_v378⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping he_v378 e_v378
            step as ⟨e_v379, he_v379⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v379 (by rw [he_v379]; exact empty_args) hinv65 h64 as ⟨v379, s66, hinv66, h_v379⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v378 dropping he_v379 e_v379
            step as ⟨e_v380, he_v380⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v380 (by rw [he_v380]; rfl) h_v379 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v380, s67, hinv67, h_v380⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v378 dropping h_v379 he_v380 e_v380 v379
            step as ⟨e_v381, he_v381⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v381 (by rw [he_v381]; rfl) h_v378 h_v380 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v381, s68, hinv68, h_v381⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_v378 h_v380 he_v381 e_v381 v378 v380
            ite_done hinv68 hG with (eo_ite_true_rep _ hx_378 h_v381)
          · ite_branch hbv_378
            step as ⟨e_v382, he_v382⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v382 (by rw [he_v382]; exact empty_args) hinv64 h64 as ⟨v382, s65, hinv65, h_v382⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping he_v382 e_v382
            step as ⟨e_v383, he_v383⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v383 (by rw [he_v383]; rfl) h_v382 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v383, s66, hinv66, h_v383⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_v382 he_v383 e_v383 v382
            ite_done hinv66 hG with (eo_ite_false_rep _ hx_378 h_v383)
          · ite_branch hbv_378
            ite_stuck hinv64 hG with hx_378)
        store_step with h_ite_v384 as ⟨v384, s65, hinv65, h_v384⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 dropping h_ite_v384
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v385, s66, hinv66, h_v385⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 h_v377 h_v384 dropping
        step as ⟨e_v386, he_v386⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v386 (by rw [he_v386]; rfl) h_v377 h_v384 h_v385 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v386, s67, hinv67, h_v386⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 h_v376 dropping h_v377 h_v384 h_v385 he_v386 e_v386 v377 v384 v385
        store_step with Store.apply_mk_rep s67 v376 v386 _ _ hinv67 h64 h_v376 h_v386 as ⟨v387, s68, hinv68, h_v387⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v375 dropping h_v376 h_v386 v376 v386
        store_step with Store.apply_mk_rep s68 v375 v387 _ _ hinv68 h64 h_v375 h_v387 as ⟨v388, s69, hinv69, h_v388⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 dropping h_v375 h_v387 v375 v387
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s69 1#u32 (1) (by scalar_tac) hinv69 h64 as ⟨v389, s70, hinv70, h_v389⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 dropping
        have h_ite_v496 := (show if_49_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_49_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s70
          rcases Store.boolean_value_term h_a0 with ⟨hx_390, hbv_390⟩ | ⟨hx_390, hbv_390⟩ | ⟨hx_390, hbv_390⟩
          · ite_branch hbv_390
            step as ⟨e_v390, he_v390⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v390 (by rw [he_v390]; exact empty_args) hinv70 h64 as ⟨v390, s71, hinv71, h_v390⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping he_v390 e_v390
            step as ⟨e_v391, he_v391⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v391 (by rw [he_v391]; exact empty_args) hinv71 h64 as ⟨v391, s72, hinv72, h_v391⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 dropping he_v391 e_v391
            have h_ite_v440 := (show if_42_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_42_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s72
              rcases Store.boolean_value_term h_a0 with ⟨hx_392, hbv_392⟩ | ⟨hx_392, hbv_392⟩ | ⟨hx_392, hbv_392⟩
              · ite_branch hbv_392
                step as ⟨e_v392, he_v392⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v392 (by rw [he_v392]; exact empty_args) hinv72 h64 as ⟨v392, s73, hinv73, h_v392⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping he_v392 e_v392
                have h_ite_v399 := (show if_37_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v4 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_37_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s73
                  rcases Store.boolean_value_term h_a0 with ⟨hx_393, hbv_393⟩ | ⟨hx_393, hbv_393⟩ | ⟨hx_393, hbv_393⟩
                  · ite_branch hbv_393
                    step as ⟨e_v393, he_v393⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v393 (by rw [he_v393]; exact empty_args) hinv73 h64 as ⟨v393, s74, hinv74, h_v393⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 dropping he_v393 e_v393
                    step as ⟨e_v394, he_v394⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v394 (by rw [he_v394]; exact empty_args) hinv74 h64 as ⟨v394, s75, hinv75, h_v394⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 h_v393 dropping he_v394 e_v394
                    step as ⟨e_v395, he_v395⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v395 (by rw [he_v395]; rfl) h_v394 h_v4 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v395, s76, hinv76, h_v395⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 h_v393 dropping h_v394 he_v395 e_v395 v394
                    step as ⟨e_v396, he_v396⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v396 (by rw [he_v396]; rfl) h_v393 h_v395 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v396, s77, hinv77, h_v396⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 dropping h_v393 h_v395 he_v396 e_v396 v393 v395
                    ite_done hinv77 hG with (eo_ite_true_rep _ hx_393 h_v396)
                  · ite_branch hbv_393
                    step as ⟨e_v397, he_v397⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v397 (by rw [he_v397]; exact empty_args) hinv73 h64 as ⟨v397, s74, hinv74, h_v397⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 dropping he_v397 e_v397
                    step as ⟨e_v398, he_v398⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v398 (by rw [he_v398]; rfl) h_v397 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v398, s75, hinv75, h_v398⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 dropping h_v397 he_v398 e_v398 v397
                    ite_done hinv75 hG with (eo_ite_false_rep _ hx_393 h_v398)
                  · ite_branch hbv_393
                    ite_stuck hinv73 hG with hx_393)
                store_step with h_ite_v399 as ⟨v399, s74, hinv74, h_v399⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 dropping h_ite_v399
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s74 0#u32 (0) (by scalar_tac) hinv74 h64 as ⟨v400, s75, hinv75, h_v400⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v392 h_v399 dropping
                step as ⟨e_v401, he_v401⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v401 (by rw [he_v401]; rfl) h_v392 h_v399 h_v400 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v401, s76, hinv76, h_v401⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping h_v392 h_v399 h_v400 he_v401 e_v401 v392 v399 v400
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s76 0#u32 (0) (by scalar_tac) hinv76 h64 as ⟨v402, s77, hinv77, h_v402⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 dropping
                step as ⟨e_v403, he_v403⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v403 (by rw [he_v403]; exact empty_args) hinv77 h64 as ⟨v403, s78, hinv78, h_v403⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 dropping he_v403 e_v403
                have h_ite_v410 := (show if_38_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_38_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s78
                  rcases Store.boolean_value_term h_a0 with ⟨hx_404, hbv_404⟩ | ⟨hx_404, hbv_404⟩ | ⟨hx_404, hbv_404⟩
                  · ite_branch hbv_404
                    step as ⟨e_v404, he_v404⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v404 (by rw [he_v404]; exact empty_args) hinv78 h64 as ⟨v404, s79, hinv79, h_v404⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 dropping he_v404 e_v404
                    step as ⟨e_v405, he_v405⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v405 (by rw [he_v405]; exact empty_args) hinv79 h64 as ⟨v405, s80, hinv80, h_v405⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 h_v404 dropping he_v405 e_v405
                    step as ⟨e_v406, he_v406⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v406 (by rw [he_v406]; rfl) h_v405 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v406, s81, hinv81, h_v406⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 h_v404 dropping h_v405 he_v406 e_v406 v405
                    step as ⟨e_v407, he_v407⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s81 e_v407 (by rw [he_v407]; rfl) h_v404 h_v406 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v407, s82, hinv82, h_v407⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_v404 h_v406 he_v407 e_v407 v404 v406
                    ite_done hinv82 hG with (eo_ite_true_rep _ hx_404 h_v407)
                  · ite_branch hbv_404
                    step as ⟨e_v408, he_v408⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v408 (by rw [he_v408]; exact empty_args) hinv78 h64 as ⟨v408, s79, hinv79, h_v408⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 dropping he_v408 e_v408
                    step as ⟨e_v409, he_v409⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v409 (by rw [he_v409]; rfl) h_v408 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v409, s80, hinv80, h_v409⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_v408 he_v409 e_v409 v408
                    ite_done hinv80 hG with (eo_ite_false_rep _ hx_404 h_v409)
                  · ite_branch hbv_404
                    ite_stuck hinv78 hG with hx_404)
                store_step with h_ite_v410 as ⟨v410, s79, hinv79, h_v410⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 dropping h_ite_v410
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v411, s80, hinv80, h_v411⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v403 h_v410 dropping
                step as ⟨e_v412, he_v412⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s80 e_v412 (by rw [he_v412]; rfl) h_v403 h_v410 h_v411 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v412, s81, hinv81, h_v412⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 dropping h_v403 h_v410 h_v411 he_v412 e_v412 v403 v410 v411
                step as ⟨e_v413, he_v413⟩
                store_step with Store.builtin_spec_len s81 e_v413 (by rw [he_v413]; rfl) h_v412 hinv81 h64 as ⟨v413, s82, hinv82, h_v413⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 dropping h_v412 he_v413 e_v413 v412
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s82 2#u32 (-2) (by scalar_tac) hinv82 h64 as ⟨v414, s83, hinv83, h_v414⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 h_v413 dropping
                step as ⟨e_v415, he_v415⟩
                store_step with Store.builtin_spec_add s83 e_v415 (by rw [he_v415]; rfl) h_v413 h_v414 hinv83 h64 as ⟨v415, s84, hinv84, h_v415⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v401 h_v402 dropping h_v413 h_v414 he_v415 e_v415 v413 v414
                step as ⟨e_v416, he_v416⟩
                store_step with Store.builtin_spec_extract s84 e_v416 (by rw [he_v416]; rfl) h_v401 h_v402 h_v415 hinv84 h64 as ⟨v416, s85, hinv85, h_v416⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping h_v401 h_v402 h_v415 he_v416 e_v416 v401 v402 v415
                ite_done hinv85 hG with (eo_ite_true_rep _ hx_392 h_v416)
              · ite_branch hbv_392
                step as ⟨e_v417, he_v417⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v417 (by rw [he_v417]; exact empty_args) hinv72 h64 as ⟨v417, s73, hinv73, h_v417⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping he_v417 e_v417
                have h_ite_v424 := (show if_39_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v4 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_39_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s73
                  rcases Store.boolean_value_term h_a0 with ⟨hx_418, hbv_418⟩ | ⟨hx_418, hbv_418⟩ | ⟨hx_418, hbv_418⟩
                  · ite_branch hbv_418
                    step as ⟨e_v418, he_v418⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v418 (by rw [he_v418]; exact empty_args) hinv73 h64 as ⟨v418, s74, hinv74, h_v418⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 dropping he_v418 e_v418
                    step as ⟨e_v419, he_v419⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v419 (by rw [he_v419]; exact empty_args) hinv74 h64 as ⟨v419, s75, hinv75, h_v419⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 h_v418 dropping he_v419 e_v419
                    step as ⟨e_v420, he_v420⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v420 (by rw [he_v420]; rfl) h_v419 h_v4 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v420, s76, hinv76, h_v420⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 h_v418 dropping h_v419 he_v420 e_v420 v419
                    step as ⟨e_v421, he_v421⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v421 (by rw [he_v421]; rfl) h_v418 h_v420 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v421, s77, hinv77, h_v421⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 dropping h_v418 h_v420 he_v421 e_v421 v418 v420
                    ite_done hinv77 hG with (eo_ite_true_rep _ hx_418 h_v421)
                  · ite_branch hbv_418
                    step as ⟨e_v422, he_v422⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v422 (by rw [he_v422]; exact empty_args) hinv73 h64 as ⟨v422, s74, hinv74, h_v422⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 dropping he_v422 e_v422
                    step as ⟨e_v423, he_v423⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v423 (by rw [he_v423]; rfl) h_v422 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v423, s75, hinv75, h_v423⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 dropping h_v422 he_v423 e_v423 v422
                    ite_done hinv75 hG with (eo_ite_false_rep _ hx_418 h_v423)
                  · ite_branch hbv_418
                    ite_stuck hinv73 hG with hx_418)
                store_step with h_ite_v424 as ⟨v424, s74, hinv74, h_v424⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 dropping h_ite_v424
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s74 0#u32 (0) (by scalar_tac) hinv74 h64 as ⟨v425, s75, hinv75, h_v425⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v417 h_v424 dropping
                step as ⟨e_v426, he_v426⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v426 (by rw [he_v426]; rfl) h_v417 h_v424 h_v425 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v426, s76, hinv76, h_v426⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping h_v417 h_v424 h_v425 he_v426 e_v426 v417 v424 v425
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s76 1#u32 (1) (by scalar_tac) hinv76 h64 as ⟨v427, s77, hinv77, h_v427⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 dropping
                step as ⟨e_v428, he_v428⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v428 (by rw [he_v428]; exact empty_args) hinv77 h64 as ⟨v428, s78, hinv78, h_v428⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 dropping he_v428 e_v428
                have h_ite_v435 := (show if_40_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_40_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s78
                  rcases Store.boolean_value_term h_a0 with ⟨hx_429, hbv_429⟩ | ⟨hx_429, hbv_429⟩ | ⟨hx_429, hbv_429⟩
                  · ite_branch hbv_429
                    step as ⟨e_v429, he_v429⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v429 (by rw [he_v429]; exact empty_args) hinv78 h64 as ⟨v429, s79, hinv79, h_v429⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 dropping he_v429 e_v429
                    step as ⟨e_v430, he_v430⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v430 (by rw [he_v430]; exact empty_args) hinv79 h64 as ⟨v430, s80, hinv80, h_v430⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 h_v429 dropping he_v430 e_v430
                    step as ⟨e_v431, he_v431⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v431 (by rw [he_v431]; rfl) h_v430 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v431, s81, hinv81, h_v431⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 h_v429 dropping h_v430 he_v431 e_v431 v430
                    step as ⟨e_v432, he_v432⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s81 e_v432 (by rw [he_v432]; rfl) h_v429 h_v431 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v432, s82, hinv82, h_v432⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_v429 h_v431 he_v432 e_v432 v429 v431
                    ite_done hinv82 hG with (eo_ite_true_rep _ hx_429 h_v432)
                  · ite_branch hbv_429
                    step as ⟨e_v433, he_v433⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v433 (by rw [he_v433]; exact empty_args) hinv78 h64 as ⟨v433, s79, hinv79, h_v433⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 dropping he_v433 e_v433
                    step as ⟨e_v434, he_v434⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v434 (by rw [he_v434]; rfl) h_v433 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v434, s80, hinv80, h_v434⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_v433 he_v434 e_v434 v433
                    ite_done hinv80 hG with (eo_ite_false_rep _ hx_429 h_v434)
                  · ite_branch hbv_429
                    ite_stuck hinv78 hG with hx_429)
                store_step with h_ite_v435 as ⟨v435, s79, hinv79, h_v435⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 dropping h_ite_v435
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v436, s80, hinv80, h_v436⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 h_v428 h_v435 dropping
                step as ⟨e_v437, he_v437⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s80 e_v437 (by rw [he_v437]; rfl) h_v428 h_v435 h_v436 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v437, s81, hinv81, h_v437⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 dropping h_v428 h_v435 h_v436 he_v437 e_v437 v428 v435 v436
                step as ⟨e_v438, he_v438⟩
                store_step with Store.builtin_spec_len s81 e_v438 (by rw [he_v438]; rfl) h_v437 hinv81 h64 as ⟨v438, s82, hinv82, h_v438⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 h_v426 h_v427 dropping h_v437 he_v438 e_v438 v437
                step as ⟨e_v439, he_v439⟩
                store_step with Store.builtin_spec_extract s82 e_v439 (by rw [he_v439]; rfl) h_v426 h_v427 h_v438 hinv82 h64 as ⟨v439, s83, hinv83, h_v439⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping h_v426 h_v427 h_v438 he_v439 e_v439 v426 v427 v438
                ite_done hinv83 hG with (eo_ite_false_rep _ hx_392 h_v439)
              · ite_branch hbv_392
                ite_stuck hinv72 hG with hx_392)
            store_step with h_ite_v440 as ⟨v440, s73, hinv73, h_v440⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 h_v391 dropping h_ite_v440
            step as ⟨e_v441, he_v441⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v441 (by rw [he_v441]; rfl) h_v391 h_v440 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v441, s74, hinv74, h_v441⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 dropping h_v391 h_v440 he_v441 e_v441 v391 v440
            store_step with ih.eo__24str_5fflatten s74 v441 _ hinv74 h64 (hG.rem hrem) h_v441 as ⟨v442, s75, hinv75, h_v442⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v390 dropping h_v441 v441
            step as ⟨e_v443, he_v443⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v443 (by rw [he_v443]; rfl) h_v390 h_v442 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v443, s76, hinv76, h_v443⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v390 h_v442 he_v443 e_v443 v390 v442
            ite_done hinv76 hG with (eo_ite_true_rep _ hx_390 h_v443)
          · ite_branch hbv_390
            step as ⟨e_v444, he_v444⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v444 (by rw [he_v444]; exact empty_args) hinv70 h64 as ⟨v444, s71, hinv71, h_v444⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping he_v444 e_v444
            have h_ite_v493 := (show if_48_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_48_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s71
              rcases Store.boolean_value_term h_a0 with ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩ | ⟨hx_445, hbv_445⟩
              · ite_branch hbv_445
                step as ⟨e_v445, he_v445⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v445 (by rw [he_v445]; exact empty_args) hinv71 h64 as ⟨v445, s72, hinv72, h_v445⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping he_v445 e_v445
                have h_ite_v452 := (show if_43_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_43_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s72
                  rcases Store.boolean_value_term h_a0 with ⟨hx_446, hbv_446⟩ | ⟨hx_446, hbv_446⟩ | ⟨hx_446, hbv_446⟩
                  · ite_branch hbv_446
                    step as ⟨e_v446, he_v446⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v446 (by rw [he_v446]; exact empty_args) hinv72 h64 as ⟨v446, s73, hinv73, h_v446⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 dropping he_v446 e_v446
                    step as ⟨e_v447, he_v447⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v447 (by rw [he_v447]; exact empty_args) hinv73 h64 as ⟨v447, s74, hinv74, h_v447⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 h_v446 dropping he_v447 e_v447
                    step as ⟨e_v448, he_v448⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v448 (by rw [he_v448]; rfl) h_v447 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v448, s75, hinv75, h_v448⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 h_v446 dropping h_v447 he_v448 e_v448 v447
                    step as ⟨e_v449, he_v449⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v449 (by rw [he_v449]; rfl) h_v446 h_v448 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v449, s76, hinv76, h_v449⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 dropping h_v446 h_v448 he_v449 e_v449 v446 v448
                    ite_done hinv76 hG with (eo_ite_true_rep _ hx_446 h_v449)
                  · ite_branch hbv_446
                    step as ⟨e_v450, he_v450⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v450 (by rw [he_v450]; exact empty_args) hinv72 h64 as ⟨v450, s73, hinv73, h_v450⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 dropping he_v450 e_v450
                    step as ⟨e_v451, he_v451⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v451 (by rw [he_v451]; rfl) h_v450 h_v4 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v451, s74, hinv74, h_v451⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 dropping h_v450 he_v451 e_v451 v450
                    ite_done hinv74 hG with (eo_ite_false_rep _ hx_446 h_v451)
                  · ite_branch hbv_446
                    ite_stuck hinv72 hG with hx_446)
                store_step with h_ite_v452 as ⟨v452, s73, hinv73, h_v452⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 dropping h_ite_v452
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by scalar_tac) hinv73 h64 as ⟨v453, s74, hinv74, h_v453⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v445 h_v452 dropping
                step as ⟨e_v454, he_v454⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s74 e_v454 (by rw [he_v454]; rfl) h_v445 h_v452 h_v453 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v454, s75, hinv75, h_v454⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping h_v445 h_v452 h_v453 he_v454 e_v454 v445 v452 v453
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s75 0#u32 (0) (by scalar_tac) hinv75 h64 as ⟨v455, s76, hinv76, h_v455⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 dropping
                step as ⟨e_v456, he_v456⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s76 e_v456 (by rw [he_v456]; exact empty_args) hinv76 h64 as ⟨v456, s77, hinv77, h_v456⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 dropping he_v456 e_v456
                have h_ite_v463 := (show if_44_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_44_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s77
                  rcases Store.boolean_value_term h_a0 with ⟨hx_457, hbv_457⟩ | ⟨hx_457, hbv_457⟩ | ⟨hx_457, hbv_457⟩
                  · ite_branch hbv_457
                    step as ⟨e_v457, he_v457⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v457 (by rw [he_v457]; exact empty_args) hinv77 h64 as ⟨v457, s78, hinv78, h_v457⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 dropping he_v457 e_v457
                    step as ⟨e_v458, he_v458⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v458 (by rw [he_v458]; exact empty_args) hinv78 h64 as ⟨v458, s79, hinv79, h_v458⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 h_v457 dropping he_v458 e_v458
                    step as ⟨e_v459, he_v459⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v459 (by rw [he_v459]; rfl) h_v458 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v459, s80, hinv80, h_v459⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 h_v457 dropping h_v458 he_v459 e_v459 v458
                    step as ⟨e_v460, he_v460⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s80 e_v460 (by rw [he_v460]; rfl) h_v457 h_v459 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v460, s81, hinv81, h_v460⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 dropping h_v457 h_v459 he_v460 e_v460 v457 v459
                    ite_done hinv81 hG with (eo_ite_true_rep _ hx_457 h_v460)
                  · ite_branch hbv_457
                    step as ⟨e_v461, he_v461⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v461 (by rw [he_v461]; exact empty_args) hinv77 h64 as ⟨v461, s78, hinv78, h_v461⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 dropping he_v461 e_v461
                    step as ⟨e_v462, he_v462⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s78 e_v462 (by rw [he_v462]; rfl) h_v461 h_v4 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v462, s79, hinv79, h_v462⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 dropping h_v461 he_v462 e_v462 v461
                    ite_done hinv79 hG with (eo_ite_false_rep _ hx_457 h_v462)
                  · ite_branch hbv_457
                    ite_stuck hinv77 hG with hx_457)
                store_step with h_ite_v463 as ⟨v463, s78, hinv78, h_v463⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 dropping h_ite_v463
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s78 0#u32 (0) (by scalar_tac) hinv78 h64 as ⟨v464, s79, hinv79, h_v464⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v456 h_v463 dropping
                step as ⟨e_v465, he_v465⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s79 e_v465 (by rw [he_v465]; rfl) h_v456 h_v463 h_v464 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v465, s80, hinv80, h_v465⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 dropping h_v456 h_v463 h_v464 he_v465 e_v465 v456 v463 v464
                step as ⟨e_v466, he_v466⟩
                store_step with Store.builtin_spec_len s80 e_v466 (by rw [he_v466]; rfl) h_v465 hinv80 h64 as ⟨v466, s81, hinv81, h_v466⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 dropping h_v465 he_v466 e_v466 v465
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s81 2#u32 (-2) (by scalar_tac) hinv81 h64 as ⟨v467, s82, hinv82, h_v467⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 h_v466 dropping
                step as ⟨e_v468, he_v468⟩
                store_step with Store.builtin_spec_add s82 e_v468 (by rw [he_v468]; rfl) h_v466 h_v467 hinv82 h64 as ⟨v468, s83, hinv83, h_v468⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v454 h_v455 dropping h_v466 h_v467 he_v468 e_v468 v466 v467
                step as ⟨e_v469, he_v469⟩
                store_step with Store.builtin_spec_extract s83 e_v469 (by rw [he_v469]; rfl) h_v454 h_v455 h_v468 hinv83 h64 as ⟨v469, s84, hinv84, h_v469⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping h_v454 h_v455 h_v468 he_v469 e_v469 v454 v455 v468
                ite_done hinv84 hG with (eo_ite_true_rep _ hx_445 h_v469)
              · ite_branch hbv_445
                step as ⟨e_v470, he_v470⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v470 (by rw [he_v470]; exact empty_args) hinv71 h64 as ⟨v470, s72, hinv72, h_v470⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping he_v470 e_v470
                have h_ite_v477 := (show if_45_eo__24eo_5fprog_5fconcat_5fcprop s72 a0 v4 ⦃ r s' => s'.Inv ∧ s72.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_45_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s72
                  rcases Store.boolean_value_term h_a0 with ⟨hx_471, hbv_471⟩ | ⟨hx_471, hbv_471⟩ | ⟨hx_471, hbv_471⟩
                  · ite_branch hbv_471
                    step as ⟨e_v471, he_v471⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v471 (by rw [he_v471]; exact empty_args) hinv72 h64 as ⟨v471, s73, hinv73, h_v471⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 dropping he_v471 e_v471
                    step as ⟨e_v472, he_v472⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v472 (by rw [he_v472]; exact empty_args) hinv73 h64 as ⟨v472, s74, hinv74, h_v472⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 h_v471 dropping he_v472 e_v472
                    step as ⟨e_v473, he_v473⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v473 (by rw [he_v473]; rfl) h_v472 h_v4 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v473, s75, hinv75, h_v473⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 h_v471 dropping h_v472 he_v473 e_v473 v472
                    step as ⟨e_v474, he_v474⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s75 e_v474 (by rw [he_v474]; rfl) h_v471 h_v473 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v474, s76, hinv76, h_v474⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 dropping h_v471 h_v473 he_v474 e_v474 v471 v473
                    ite_done hinv76 hG with (eo_ite_true_rep _ hx_471 h_v474)
                  · ite_branch hbv_471
                    step as ⟨e_v475, he_v475⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v475 (by rw [he_v475]; exact empty_args) hinv72 h64 as ⟨v475, s73, hinv73, h_v475⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 dropping he_v475 e_v475
                    step as ⟨e_v476, he_v476⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s73 e_v476 (by rw [he_v476]; rfl) h_v475 h_v4 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v476, s74, hinv74, h_v476⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 dropping h_v475 he_v476 e_v476 v475
                    ite_done hinv74 hG with (eo_ite_false_rep _ hx_471 h_v476)
                  · ite_branch hbv_471
                    ite_stuck hinv72 hG with hx_471)
                store_step with h_ite_v477 as ⟨v477, s73, hinv73, h_v477⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 dropping h_ite_v477
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by scalar_tac) hinv73 h64 as ⟨v478, s74, hinv74, h_v478⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v470 h_v477 dropping
                step as ⟨e_v479, he_v479⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s74 e_v479 (by rw [he_v479]; rfl) h_v470 h_v477 h_v478 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v479, s75, hinv75, h_v479⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping h_v470 h_v477 h_v478 he_v479 e_v479 v470 v477 v478
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by scalar_tac) hinv75 h64 as ⟨v480, s76, hinv76, h_v480⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 dropping
                step as ⟨e_v481, he_v481⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s76 e_v481 (by rw [he_v481]; exact empty_args) hinv76 h64 as ⟨v481, s77, hinv77, h_v481⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 dropping he_v481 e_v481
                have h_ite_v488 := (show if_46_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_46_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s77
                  rcases Store.boolean_value_term h_a0 with ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩
                  · ite_branch hbv_482
                    step as ⟨e_v482, he_v482⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v482 (by rw [he_v482]; exact empty_args) hinv77 h64 as ⟨v482, s78, hinv78, h_v482⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 dropping he_v482 e_v482
                    step as ⟨e_v483, he_v483⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v483 (by rw [he_v483]; exact empty_args) hinv78 h64 as ⟨v483, s79, hinv79, h_v483⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 h_v482 dropping he_v483 e_v483
                    step as ⟨e_v484, he_v484⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v484 (by rw [he_v484]; rfl) h_v483 h_v4 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v484, s80, hinv80, h_v484⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 h_v482 dropping h_v483 he_v484 e_v484 v483
                    step as ⟨e_v485, he_v485⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s80 e_v485 (by rw [he_v485]; rfl) h_v482 h_v484 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v485, s81, hinv81, h_v485⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 dropping h_v482 h_v484 he_v485 e_v485 v482 v484
                    ite_done hinv81 hG with (eo_ite_true_rep _ hx_482 h_v485)
                  · ite_branch hbv_482
                    step as ⟨e_v486, he_v486⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v486 (by rw [he_v486]; exact empty_args) hinv77 h64 as ⟨v486, s78, hinv78, h_v486⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 dropping he_v486 e_v486
                    step as ⟨e_v487, he_v487⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s78 e_v487 (by rw [he_v487]; rfl) h_v486 h_v4 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v487, s79, hinv79, h_v487⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 dropping h_v486 he_v487 e_v487 v486
                    ite_done hinv79 hG with (eo_ite_false_rep _ hx_482 h_v487)
                  · ite_branch hbv_482
                    ite_stuck hinv77 hG with hx_482)
                store_step with h_ite_v488 as ⟨v488, s78, hinv78, h_v488⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 dropping h_ite_v488
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s78 0#u32 (0) (by scalar_tac) hinv78 h64 as ⟨v489, s79, hinv79, h_v489⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 h_v481 h_v488 dropping
                step as ⟨e_v490, he_v490⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s79 e_v490 (by rw [he_v490]; rfl) h_v481 h_v488 h_v489 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v490, s80, hinv80, h_v490⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 dropping h_v481 h_v488 h_v489 he_v490 e_v490 v481 v488 v489
                step as ⟨e_v491, he_v491⟩
                store_step with Store.builtin_spec_len s80 e_v491 (by rw [he_v491]; rfl) h_v490 hinv80 h64 as ⟨v491, s81, hinv81, h_v491⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 h_v479 h_v480 dropping h_v490 he_v491 e_v491 v490
                step as ⟨e_v492, he_v492⟩
                store_step with Store.builtin_spec_extract s81 e_v492 (by rw [he_v492]; rfl) h_v479 h_v480 h_v491 hinv81 h64 as ⟨v492, s82, hinv82, h_v492⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping h_v479 h_v480 h_v491 he_v492 e_v492 v479 v480 v491
                ite_done hinv82 hG with (eo_ite_false_rep _ hx_445 h_v492)
              · ite_branch hbv_445
                ite_stuck hinv71 hG with hx_445)
            store_step with h_ite_v493 as ⟨v493, s72, hinv72, h_v493⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v444 dropping h_ite_v493
            step as ⟨e_v494, he_v494⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v494 (by rw [he_v494]; rfl) h_v444 h_v493 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v494, s73, hinv73, h_v494⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v444 h_v493 he_v494 e_v494 v444 v493
            store_step with ih.eo__24str_5fflatten s73 v494 _ hinv73 h64 (hG.rem hrem) h_v494 as ⟨v495, s74, hinv74, h_v495⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v494 v494
            ite_done hinv74 hG with (eo_ite_false_rep _ hx_390 h_v495)
          · ite_branch hbv_390
            ite_stuck hinv70 hG with hx_390)
        store_step with h_ite_v496 as ⟨v496, s71, hinv71, h_v496⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_ite_v496
        have h_ite_v525 := (show if_52_eo__24eo_5fprog_5fconcat_5fcprop s71 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s71.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_52_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s71
          rcases Store.boolean_value_term h_a0 with ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩ | ⟨hx_497, hbv_497⟩
          · ite_branch hbv_497
            step as ⟨e_v497, he_v497⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v497 (by rw [he_v497]; exact empty_args) hinv71 h64 as ⟨v497, s72, hinv72, h_v497⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping he_v497 e_v497
            step as ⟨e_v498, he_v498⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v498 (by rw [he_v498]; exact empty_args) hinv72 h64 as ⟨v498, s73, hinv73, h_v498⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping he_v498 e_v498
            step as ⟨e_v499, he_v499⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v499 (by rw [he_v499]; exact empty_args) hinv73 h64 as ⟨v499, s74, hinv74, h_v499⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 dropping he_v499 e_v499
            have h_ite_v506 := (show if_50_eo__24eo_5fprog_5fconcat_5fcprop s74 a0 v7 ⦃ r s' => s'.Inv ∧ s74.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_50_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s74
              rcases Store.boolean_value_term h_a0 with ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩ | ⟨hx_500, hbv_500⟩
              · ite_branch hbv_500
                step as ⟨e_v500, he_v500⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v500 (by rw [he_v500]; exact empty_args) hinv74 h64 as ⟨v500, s75, hinv75, h_v500⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping he_v500 e_v500
                step as ⟨e_v501, he_v501⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s75 e_v501 (by rw [he_v501]; exact empty_args) hinv75 h64 as ⟨v501, s76, hinv76, h_v501⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v500 dropping he_v501 e_v501
                step as ⟨e_v502, he_v502⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v502 (by rw [he_v502]; rfl) h_v501 h_v7 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v502, s77, hinv77, h_v502⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v500 dropping h_v501 he_v502 e_v502 v501
                step as ⟨e_v503, he_v503⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v503 (by rw [he_v503]; rfl) h_v500 h_v502 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v503, s78, hinv78, h_v503⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_v500 h_v502 he_v503 e_v503 v500 v502
                ite_done hinv78 hG with (eo_ite_true_rep _ hx_500 h_v503)
              · ite_branch hbv_500
                step as ⟨e_v504, he_v504⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v504 (by rw [he_v504]; exact empty_args) hinv74 h64 as ⟨v504, s75, hinv75, h_v504⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping he_v504 e_v504
                step as ⟨e_v505, he_v505⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v505 (by rw [he_v505]; rfl) h_v504 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v505, s76, hinv76, h_v505⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_v504 he_v505 e_v505 v504
                ite_done hinv76 hG with (eo_ite_false_rep _ hx_500 h_v505)
              · ite_branch hbv_500
                ite_stuck hinv74 hG with hx_500)
            store_step with h_ite_v506 as ⟨v506, s75, hinv75, h_v506⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 dropping h_ite_v506
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by scalar_tac) hinv75 h64 as ⟨v507, s76, hinv76, h_v507⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 h_v499 h_v506 dropping
            step as ⟨e_v508, he_v508⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s76 e_v508 (by rw [he_v508]; rfl) h_v499 h_v506 h_v507 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v508, s77, hinv77, h_v508⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 h_v498 dropping h_v499 h_v506 h_v507 he_v508 e_v508 v499 v506 v507
            step as ⟨e_v509, he_v509⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v509 (by rw [he_v509]; rfl) h_v498 h_v508 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v509, s78, hinv78, h_v509⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping h_v498 h_v508 he_v509 e_v509 v498 v508
            store_step with ih.eo__24str_5fflatten s78 v509 _ hinv78 h64 (hG.rem hrem) h_v509 as ⟨v510, s79, hinv79, h_v510⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v497 dropping h_v509 v509
            step as ⟨e_v511, he_v511⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s79 e_v511 (by rw [he_v511]; rfl) h_v497 h_v510 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v511, s80, hinv80, h_v511⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v497 h_v510 he_v511 e_v511 v497 v510
            ite_done hinv80 hG with (eo_ite_true_rep _ hx_497 h_v511)
          · ite_branch hbv_497
            step as ⟨e_v512, he_v512⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v512 (by rw [he_v512]; exact empty_args) hinv71 h64 as ⟨v512, s72, hinv72, h_v512⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping he_v512 e_v512
            step as ⟨e_v513, he_v513⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v513 (by rw [he_v513]; exact empty_args) hinv72 h64 as ⟨v513, s73, hinv73, h_v513⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 dropping he_v513 e_v513
            have h_ite_v520 := (show if_51_eo__24eo_5fprog_5fconcat_5fcprop s73 a0 v7 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_51_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s73
              rcases Store.boolean_value_term h_a0 with ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩ | ⟨hx_514, hbv_514⟩
              · ite_branch hbv_514
                step as ⟨e_v514, he_v514⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v514 (by rw [he_v514]; exact empty_args) hinv73 h64 as ⟨v514, s74, hinv74, h_v514⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping he_v514 e_v514
                step as ⟨e_v515, he_v515⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v515 (by rw [he_v515]; exact empty_args) hinv74 h64 as ⟨v515, s75, hinv75, h_v515⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v514 dropping he_v515 e_v515
                step as ⟨e_v516, he_v516⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v516 (by rw [he_v516]; rfl) h_v515 h_v7 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v516, s76, hinv76, h_v516⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v514 dropping h_v515 he_v516 e_v516 v515
                step as ⟨e_v517, he_v517⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v517 (by rw [he_v517]; rfl) h_v514 h_v516 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v517, s77, hinv77, h_v517⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_v514 h_v516 he_v517 e_v517 v514 v516
                ite_done hinv77 hG with (eo_ite_true_rep _ hx_514 h_v517)
              · ite_branch hbv_514
                step as ⟨e_v518, he_v518⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v518 (by rw [he_v518]; exact empty_args) hinv73 h64 as ⟨v518, s74, hinv74, h_v518⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping he_v518 e_v518
                step as ⟨e_v519, he_v519⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v519 (by rw [he_v519]; rfl) h_v518 h_v7 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v519, s75, hinv75, h_v519⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_v518 he_v519 e_v519 v518
                ite_done hinv75 hG with (eo_ite_false_rep _ hx_514 h_v519)
              · ite_branch hbv_514
                ite_stuck hinv73 hG with hx_514)
            store_step with h_ite_v520 as ⟨v520, s74, hinv74, h_v520⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 dropping h_ite_v520
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s74 1#u32 (1) (by scalar_tac) hinv74 h64 as ⟨v521, s75, hinv75, h_v521⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 h_v513 h_v520 dropping
            step as ⟨e_v522, he_v522⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s75 e_v522 (by rw [he_v522]; rfl) h_v513 h_v520 h_v521 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v522, s76, hinv76, h_v522⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 h_v512 dropping h_v513 h_v520 h_v521 he_v522 e_v522 v513 v520 v521
            step as ⟨e_v523, he_v523⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v523 (by rw [he_v523]; rfl) h_v512 h_v522 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v523, s77, hinv77, h_v523⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v512 h_v522 he_v523 e_v523 v512 v522
            store_step with ih.eo__24str_5fflatten s77 v523 _ hinv77 h64 (hG.rem hrem) h_v523 as ⟨v524, s78, hinv78, h_v524⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_v523 v523
            ite_done hinv78 hG with (eo_ite_false_rep _ hx_497 h_v524)
          · ite_branch hbv_497
            ite_stuck hinv71 hG with hx_497)
        store_step with h_ite_v525 as ⟨v525, s72, hinv72, h_v525⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 h_v496 dropping h_ite_v525
        store_step with ih.eo__24str_5foverlap_5frec s72 v496 v525 _ _ hinv72 h64 (hG.rem hrem) h_v496 h_v525 as ⟨v526, s73, hinv73, h_v526⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 h_v389 dropping h_v496 h_v525 v496 v525
        step as ⟨e_v527, he_v527⟩
        store_step with Store.builtin_spec_add s73 e_v527 (by rw [he_v527]; rfl) h_v389 h_v526 hinv73 h64 as ⟨v527, s74, hinv74, h_v527⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 h_v388 dropping h_v389 h_v526 he_v527 e_v527 v389 v526
        store_step with Store.apply_mk_rep s74 v388 v527 _ _ hinv74 h64 h_v388 h_v527 as ⟨v528, s75, hinv75, h_v528⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v374 dropping h_v388 h_v527 v388 v527
        store_step with Store.apply_mk_rep s75 v374 v528 _ _ hinv75 h64 h_v374 h_v528 as ⟨v529, s76, hinv76, h_v529⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 dropping h_v374 h_v528 v374 v528
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s76 1#u32 (1) (by scalar_tac) hinv76 h64 as ⟨v530, s77, hinv77, h_v530⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 dropping
        have h_ite_v637 := (show if_65_eo__24eo_5fprog_5fconcat_5fcprop s77 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s77.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_65_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s77
          rcases Store.boolean_value_term h_a0 with ⟨hx_531, hbv_531⟩ | ⟨hx_531, hbv_531⟩ | ⟨hx_531, hbv_531⟩
          · ite_branch hbv_531
            step as ⟨e_v531, he_v531⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v531 (by rw [he_v531]; exact empty_args) hinv77 h64 as ⟨v531, s78, hinv78, h_v531⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping he_v531 e_v531
            step as ⟨e_v532, he_v532⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v532 (by rw [he_v532]; exact empty_args) hinv78 h64 as ⟨v532, s79, hinv79, h_v532⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 dropping he_v532 e_v532
            have h_ite_v581 := (show if_58_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_58_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s79
              rcases Store.boolean_value_term h_a0 with ⟨hx_533, hbv_533⟩ | ⟨hx_533, hbv_533⟩ | ⟨hx_533, hbv_533⟩
              · ite_branch hbv_533
                step as ⟨e_v533, he_v533⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v533 (by rw [he_v533]; exact empty_args) hinv79 h64 as ⟨v533, s80, hinv80, h_v533⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping he_v533 e_v533
                have h_ite_v540 := (show if_53_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v4 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_53_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s80
                  rcases Store.boolean_value_term h_a0 with ⟨hx_534, hbv_534⟩ | ⟨hx_534, hbv_534⟩ | ⟨hx_534, hbv_534⟩
                  · ite_branch hbv_534
                    step as ⟨e_v534, he_v534⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v534 (by rw [he_v534]; exact empty_args) hinv80 h64 as ⟨v534, s81, hinv81, h_v534⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 dropping he_v534 e_v534
                    step as ⟨e_v535, he_v535⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v535 (by rw [he_v535]; exact empty_args) hinv81 h64 as ⟨v535, s82, hinv82, h_v535⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 h_v534 dropping he_v535 e_v535
                    step as ⟨e_v536, he_v536⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v536 (by rw [he_v536]; rfl) h_v535 h_v4 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v536, s83, hinv83, h_v536⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 h_v534 dropping h_v535 he_v536 e_v536 v535
                    step as ⟨e_v537, he_v537⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v537 (by rw [he_v537]; rfl) h_v534 h_v536 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v537, s84, hinv84, h_v537⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 dropping h_v534 h_v536 he_v537 e_v537 v534 v536
                    ite_done hinv84 hG with (eo_ite_true_rep _ hx_534 h_v537)
                  · ite_branch hbv_534
                    step as ⟨e_v538, he_v538⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v538 (by rw [he_v538]; exact empty_args) hinv80 h64 as ⟨v538, s81, hinv81, h_v538⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 dropping he_v538 e_v538
                    step as ⟨e_v539, he_v539⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v539 (by rw [he_v539]; rfl) h_v538 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v539, s82, hinv82, h_v539⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 dropping h_v538 he_v539 e_v539 v538
                    ite_done hinv82 hG with (eo_ite_false_rep _ hx_534 h_v539)
                  · ite_branch hbv_534
                    ite_stuck hinv80 hG with hx_534)
                store_step with h_ite_v540 as ⟨v540, s81, hinv81, h_v540⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 dropping h_ite_v540
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s81 0#u32 (0) (by scalar_tac) hinv81 h64 as ⟨v541, s82, hinv82, h_v541⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v533 h_v540 dropping
                step as ⟨e_v542, he_v542⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v542 (by rw [he_v542]; rfl) h_v533 h_v540 h_v541 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v542, s83, hinv83, h_v542⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping h_v533 h_v540 h_v541 he_v542 e_v542 v533 v540 v541
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s83 0#u32 (0) (by scalar_tac) hinv83 h64 as ⟨v543, s84, hinv84, h_v543⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 dropping
                step as ⟨e_v544, he_v544⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v544 (by rw [he_v544]; exact empty_args) hinv84 h64 as ⟨v544, s85, hinv85, h_v544⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 dropping he_v544 e_v544
                have h_ite_v551 := (show if_54_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_54_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s85
                  rcases Store.boolean_value_term h_a0 with ⟨hx_545, hbv_545⟩ | ⟨hx_545, hbv_545⟩ | ⟨hx_545, hbv_545⟩
                  · ite_branch hbv_545
                    step as ⟨e_v545, he_v545⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v545 (by rw [he_v545]; exact empty_args) hinv85 h64 as ⟨v545, s86, hinv86, h_v545⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 dropping he_v545 e_v545
                    step as ⟨e_v546, he_v546⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v546 (by rw [he_v546]; exact empty_args) hinv86 h64 as ⟨v546, s87, hinv87, h_v546⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 h_v545 dropping he_v546 e_v546
                    step as ⟨e_v547, he_v547⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v547 (by rw [he_v547]; rfl) h_v546 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v547, s88, hinv88, h_v547⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 h_v545 dropping h_v546 he_v547 e_v547 v546
                    step as ⟨e_v548, he_v548⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v548 (by rw [he_v548]; rfl) h_v545 h_v547 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v548, s89, hinv89, h_v548⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_v545 h_v547 he_v548 e_v548 v545 v547
                    ite_done hinv89 hG with (eo_ite_true_rep _ hx_545 h_v548)
                  · ite_branch hbv_545
                    step as ⟨e_v549, he_v549⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v549 (by rw [he_v549]; exact empty_args) hinv85 h64 as ⟨v549, s86, hinv86, h_v549⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 dropping he_v549 e_v549
                    step as ⟨e_v550, he_v550⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v550 (by rw [he_v550]; rfl) h_v549 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v550, s87, hinv87, h_v550⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_v549 he_v550 e_v550 v549
                    ite_done hinv87 hG with (eo_ite_false_rep _ hx_545 h_v550)
                  · ite_branch hbv_545
                    ite_stuck hinv85 hG with hx_545)
                store_step with h_ite_v551 as ⟨v551, s86, hinv86, h_v551⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 dropping h_ite_v551
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v552, s87, hinv87, h_v552⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v544 h_v551 dropping
                step as ⟨e_v553, he_v553⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v553 (by rw [he_v553]; rfl) h_v544 h_v551 h_v552 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v553, s88, hinv88, h_v553⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 dropping h_v544 h_v551 h_v552 he_v553 e_v553 v544 v551 v552
                step as ⟨e_v554, he_v554⟩
                store_step with Store.builtin_spec_len s88 e_v554 (by rw [he_v554]; rfl) h_v553 hinv88 h64 as ⟨v554, s89, hinv89, h_v554⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 dropping h_v553 he_v554 e_v554 v553
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s89 2#u32 (-2) (by scalar_tac) hinv89 h64 as ⟨v555, s90, hinv90, h_v555⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 h_v554 dropping
                step as ⟨e_v556, he_v556⟩
                store_step with Store.builtin_spec_add s90 e_v556 (by rw [he_v556]; rfl) h_v554 h_v555 hinv90 h64 as ⟨v556, s91, hinv91, h_v556⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v542 h_v543 dropping h_v554 h_v555 he_v556 e_v556 v554 v555
                step as ⟨e_v557, he_v557⟩
                store_step with Store.builtin_spec_extract s91 e_v557 (by rw [he_v557]; rfl) h_v542 h_v543 h_v556 hinv91 h64 as ⟨v557, s92, hinv92, h_v557⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping h_v542 h_v543 h_v556 he_v557 e_v557 v542 v543 v556
                ite_done hinv92 hG with (eo_ite_true_rep _ hx_533 h_v557)
              · ite_branch hbv_533
                step as ⟨e_v558, he_v558⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v558 (by rw [he_v558]; exact empty_args) hinv79 h64 as ⟨v558, s80, hinv80, h_v558⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping he_v558 e_v558
                have h_ite_v565 := (show if_55_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v4 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_55_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s80
                  rcases Store.boolean_value_term h_a0 with ⟨hx_559, hbv_559⟩ | ⟨hx_559, hbv_559⟩ | ⟨hx_559, hbv_559⟩
                  · ite_branch hbv_559
                    step as ⟨e_v559, he_v559⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v559 (by rw [he_v559]; exact empty_args) hinv80 h64 as ⟨v559, s81, hinv81, h_v559⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 dropping he_v559 e_v559
                    step as ⟨e_v560, he_v560⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v560 (by rw [he_v560]; exact empty_args) hinv81 h64 as ⟨v560, s82, hinv82, h_v560⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 h_v559 dropping he_v560 e_v560
                    step as ⟨e_v561, he_v561⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v561 (by rw [he_v561]; rfl) h_v560 h_v4 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v561, s83, hinv83, h_v561⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 h_v559 dropping h_v560 he_v561 e_v561 v560
                    step as ⟨e_v562, he_v562⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v562 (by rw [he_v562]; rfl) h_v559 h_v561 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v562, s84, hinv84, h_v562⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 dropping h_v559 h_v561 he_v562 e_v562 v559 v561
                    ite_done hinv84 hG with (eo_ite_true_rep _ hx_559 h_v562)
                  · ite_branch hbv_559
                    step as ⟨e_v563, he_v563⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v563 (by rw [he_v563]; exact empty_args) hinv80 h64 as ⟨v563, s81, hinv81, h_v563⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 dropping he_v563 e_v563
                    step as ⟨e_v564, he_v564⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v564 (by rw [he_v564]; rfl) h_v563 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v564, s82, hinv82, h_v564⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 dropping h_v563 he_v564 e_v564 v563
                    ite_done hinv82 hG with (eo_ite_false_rep _ hx_559 h_v564)
                  · ite_branch hbv_559
                    ite_stuck hinv80 hG with hx_559)
                store_step with h_ite_v565 as ⟨v565, s81, hinv81, h_v565⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 dropping h_ite_v565
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s81 0#u32 (0) (by scalar_tac) hinv81 h64 as ⟨v566, s82, hinv82, h_v566⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v558 h_v565 dropping
                step as ⟨e_v567, he_v567⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v567 (by rw [he_v567]; rfl) h_v558 h_v565 h_v566 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v567, s83, hinv83, h_v567⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping h_v558 h_v565 h_v566 he_v567 e_v567 v558 v565 v566
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s83 1#u32 (1) (by scalar_tac) hinv83 h64 as ⟨v568, s84, hinv84, h_v568⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 dropping
                step as ⟨e_v569, he_v569⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v569 (by rw [he_v569]; exact empty_args) hinv84 h64 as ⟨v569, s85, hinv85, h_v569⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 dropping he_v569 e_v569
                have h_ite_v576 := (show if_56_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_56_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s85
                  rcases Store.boolean_value_term h_a0 with ⟨hx_570, hbv_570⟩ | ⟨hx_570, hbv_570⟩ | ⟨hx_570, hbv_570⟩
                  · ite_branch hbv_570
                    step as ⟨e_v570, he_v570⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v570 (by rw [he_v570]; exact empty_args) hinv85 h64 as ⟨v570, s86, hinv86, h_v570⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 dropping he_v570 e_v570
                    step as ⟨e_v571, he_v571⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v571 (by rw [he_v571]; exact empty_args) hinv86 h64 as ⟨v571, s87, hinv87, h_v571⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 h_v570 dropping he_v571 e_v571
                    step as ⟨e_v572, he_v572⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v572 (by rw [he_v572]; rfl) h_v571 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v572, s88, hinv88, h_v572⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 h_v570 dropping h_v571 he_v572 e_v572 v571
                    step as ⟨e_v573, he_v573⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v573 (by rw [he_v573]; rfl) h_v570 h_v572 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v573, s89, hinv89, h_v573⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_v570 h_v572 he_v573 e_v573 v570 v572
                    ite_done hinv89 hG with (eo_ite_true_rep _ hx_570 h_v573)
                  · ite_branch hbv_570
                    step as ⟨e_v574, he_v574⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v574 (by rw [he_v574]; exact empty_args) hinv85 h64 as ⟨v574, s86, hinv86, h_v574⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 dropping he_v574 e_v574
                    step as ⟨e_v575, he_v575⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v575 (by rw [he_v575]; rfl) h_v574 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v575, s87, hinv87, h_v575⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_v574 he_v575 e_v575 v574
                    ite_done hinv87 hG with (eo_ite_false_rep _ hx_570 h_v575)
                  · ite_branch hbv_570
                    ite_stuck hinv85 hG with hx_570)
                store_step with h_ite_v576 as ⟨v576, s86, hinv86, h_v576⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 dropping h_ite_v576
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v577, s87, hinv87, h_v577⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 h_v569 h_v576 dropping
                step as ⟨e_v578, he_v578⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v578 (by rw [he_v578]; rfl) h_v569 h_v576 h_v577 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v578, s88, hinv88, h_v578⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 dropping h_v569 h_v576 h_v577 he_v578 e_v578 v569 v576 v577
                step as ⟨e_v579, he_v579⟩
                store_step with Store.builtin_spec_len s88 e_v579 (by rw [he_v579]; rfl) h_v578 hinv88 h64 as ⟨v579, s89, hinv89, h_v579⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 h_v567 h_v568 dropping h_v578 he_v579 e_v579 v578
                step as ⟨e_v580, he_v580⟩
                store_step with Store.builtin_spec_extract s89 e_v580 (by rw [he_v580]; rfl) h_v567 h_v568 h_v579 hinv89 h64 as ⟨v580, s90, hinv90, h_v580⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping h_v567 h_v568 h_v579 he_v580 e_v580 v567 v568 v579
                ite_done hinv90 hG with (eo_ite_false_rep _ hx_533 h_v580)
              · ite_branch hbv_533
                ite_stuck hinv79 hG with hx_533)
            store_step with h_ite_v581 as ⟨v581, s80, hinv80, h_v581⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 h_v532 dropping h_ite_v581
            step as ⟨e_v582, he_v582⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v582 (by rw [he_v582]; rfl) h_v532 h_v581 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v582, s81, hinv81, h_v582⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 dropping h_v532 h_v581 he_v582 e_v582 v532 v581
            store_step with ih.eo__24str_5fflatten s81 v582 _ hinv81 h64 (hG.rem hrem) h_v582 as ⟨v583, s82, hinv82, h_v583⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v531 dropping h_v582 v582
            step as ⟨e_v584, he_v584⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v584 (by rw [he_v584]; rfl) h_v531 h_v583 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v584, s83, hinv83, h_v584⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping h_v531 h_v583 he_v584 e_v584 v531 v583
            ite_done hinv83 hG with (eo_ite_true_rep _ hx_531 h_v584)
          · ite_branch hbv_531
            step as ⟨e_v585, he_v585⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s77 e_v585 (by rw [he_v585]; exact empty_args) hinv77 h64 as ⟨v585, s78, hinv78, h_v585⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping he_v585 e_v585
            have h_ite_v634 := (show if_64_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_64_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s78
              rcases Store.boolean_value_term h_a0 with ⟨hx_586, hbv_586⟩ | ⟨hx_586, hbv_586⟩ | ⟨hx_586, hbv_586⟩
              · ite_branch hbv_586
                step as ⟨e_v586, he_v586⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v586 (by rw [he_v586]; exact empty_args) hinv78 h64 as ⟨v586, s79, hinv79, h_v586⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping he_v586 e_v586
                have h_ite_v593 := (show if_59_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_59_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s79
                  rcases Store.boolean_value_term h_a0 with ⟨hx_587, hbv_587⟩ | ⟨hx_587, hbv_587⟩ | ⟨hx_587, hbv_587⟩
                  · ite_branch hbv_587
                    step as ⟨e_v587, he_v587⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v587 (by rw [he_v587]; exact empty_args) hinv79 h64 as ⟨v587, s80, hinv80, h_v587⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 dropping he_v587 e_v587
                    step as ⟨e_v588, he_v588⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v588 (by rw [he_v588]; exact empty_args) hinv80 h64 as ⟨v588, s81, hinv81, h_v588⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 h_v587 dropping he_v588 e_v588
                    step as ⟨e_v589, he_v589⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v589 (by rw [he_v589]; rfl) h_v588 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v589, s82, hinv82, h_v589⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 h_v587 dropping h_v588 he_v589 e_v589 v588
                    step as ⟨e_v590, he_v590⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v590 (by rw [he_v590]; rfl) h_v587 h_v589 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v590, s83, hinv83, h_v590⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 dropping h_v587 h_v589 he_v590 e_v590 v587 v589
                    ite_done hinv83 hG with (eo_ite_true_rep _ hx_587 h_v590)
                  · ite_branch hbv_587
                    step as ⟨e_v591, he_v591⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v591 (by rw [he_v591]; exact empty_args) hinv79 h64 as ⟨v591, s80, hinv80, h_v591⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 dropping he_v591 e_v591
                    step as ⟨e_v592, he_v592⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v592 (by rw [he_v592]; rfl) h_v591 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v592, s81, hinv81, h_v592⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 dropping h_v591 he_v592 e_v592 v591
                    ite_done hinv81 hG with (eo_ite_false_rep _ hx_587 h_v592)
                  · ite_branch hbv_587
                    ite_stuck hinv79 hG with hx_587)
                store_step with h_ite_v593 as ⟨v593, s80, hinv80, h_v593⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 dropping h_ite_v593
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by scalar_tac) hinv80 h64 as ⟨v594, s81, hinv81, h_v594⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v586 h_v593 dropping
                step as ⟨e_v595, he_v595⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s81 e_v595 (by rw [he_v595]; rfl) h_v586 h_v593 h_v594 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v595, s82, hinv82, h_v595⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping h_v586 h_v593 h_v594 he_v595 e_v595 v586 v593 v594
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s82 0#u32 (0) (by scalar_tac) hinv82 h64 as ⟨v596, s83, hinv83, h_v596⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 dropping
                step as ⟨e_v597, he_v597⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v597 (by rw [he_v597]; exact empty_args) hinv83 h64 as ⟨v597, s84, hinv84, h_v597⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 dropping he_v597 e_v597
                have h_ite_v604 := (show if_60_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_60_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s84
                  rcases Store.boolean_value_term h_a0 with ⟨hx_598, hbv_598⟩ | ⟨hx_598, hbv_598⟩ | ⟨hx_598, hbv_598⟩
                  · ite_branch hbv_598
                    step as ⟨e_v598, he_v598⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v598 (by rw [he_v598]; exact empty_args) hinv84 h64 as ⟨v598, s85, hinv85, h_v598⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 dropping he_v598 e_v598
                    step as ⟨e_v599, he_v599⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v599 (by rw [he_v599]; exact empty_args) hinv85 h64 as ⟨v599, s86, hinv86, h_v599⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 h_v598 dropping he_v599 e_v599
                    step as ⟨e_v600, he_v600⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v600 (by rw [he_v600]; rfl) h_v599 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v600, s87, hinv87, h_v600⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 h_v598 dropping h_v599 he_v600 e_v600 v599
                    step as ⟨e_v601, he_v601⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v601 (by rw [he_v601]; rfl) h_v598 h_v600 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v601, s88, hinv88, h_v601⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 dropping h_v598 h_v600 he_v601 e_v601 v598 v600
                    ite_done hinv88 hG with (eo_ite_true_rep _ hx_598 h_v601)
                  · ite_branch hbv_598
                    step as ⟨e_v602, he_v602⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v602 (by rw [he_v602]; exact empty_args) hinv84 h64 as ⟨v602, s85, hinv85, h_v602⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 dropping he_v602 e_v602
                    step as ⟨e_v603, he_v603⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v603 (by rw [he_v603]; rfl) h_v602 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v603, s86, hinv86, h_v603⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 dropping h_v602 he_v603 e_v603 v602
                    ite_done hinv86 hG with (eo_ite_false_rep _ hx_598 h_v603)
                  · ite_branch hbv_598
                    ite_stuck hinv84 hG with hx_598)
                store_step with h_ite_v604 as ⟨v604, s85, hinv85, h_v604⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 dropping h_ite_v604
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v605, s86, hinv86, h_v605⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v597 h_v604 dropping
                step as ⟨e_v606, he_v606⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v606 (by rw [he_v606]; rfl) h_v597 h_v604 h_v605 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v606, s87, hinv87, h_v606⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 dropping h_v597 h_v604 h_v605 he_v606 e_v606 v597 v604 v605
                step as ⟨e_v607, he_v607⟩
                store_step with Store.builtin_spec_len s87 e_v607 (by rw [he_v607]; rfl) h_v606 hinv87 h64 as ⟨v607, s88, hinv88, h_v607⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 dropping h_v606 he_v607 e_v607 v606
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s88 2#u32 (-2) (by scalar_tac) hinv88 h64 as ⟨v608, s89, hinv89, h_v608⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 h_v607 dropping
                step as ⟨e_v609, he_v609⟩
                store_step with Store.builtin_spec_add s89 e_v609 (by rw [he_v609]; rfl) h_v607 h_v608 hinv89 h64 as ⟨v609, s90, hinv90, h_v609⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v595 h_v596 dropping h_v607 h_v608 he_v609 e_v609 v607 v608
                step as ⟨e_v610, he_v610⟩
                store_step with Store.builtin_spec_extract s90 e_v610 (by rw [he_v610]; rfl) h_v595 h_v596 h_v609 hinv90 h64 as ⟨v610, s91, hinv91, h_v610⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping h_v595 h_v596 h_v609 he_v610 e_v610 v595 v596 v609
                ite_done hinv91 hG with (eo_ite_true_rep _ hx_586 h_v610)
              · ite_branch hbv_586
                step as ⟨e_v611, he_v611⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v611 (by rw [he_v611]; exact empty_args) hinv78 h64 as ⟨v611, s79, hinv79, h_v611⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping he_v611 e_v611
                have h_ite_v618 := (show if_61_eo__24eo_5fprog_5fconcat_5fcprop s79 a0 v4 ⦃ r s' => s'.Inv ∧ s79.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_61_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s79
                  rcases Store.boolean_value_term h_a0 with ⟨hx_612, hbv_612⟩ | ⟨hx_612, hbv_612⟩ | ⟨hx_612, hbv_612⟩
                  · ite_branch hbv_612
                    step as ⟨e_v612, he_v612⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v612 (by rw [he_v612]; exact empty_args) hinv79 h64 as ⟨v612, s80, hinv80, h_v612⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 dropping he_v612 e_v612
                    step as ⟨e_v613, he_v613⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v613 (by rw [he_v613]; exact empty_args) hinv80 h64 as ⟨v613, s81, hinv81, h_v613⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 h_v612 dropping he_v613 e_v613
                    step as ⟨e_v614, he_v614⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v614 (by rw [he_v614]; rfl) h_v613 h_v4 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v614, s82, hinv82, h_v614⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 h_v612 dropping h_v613 he_v614 e_v614 v613
                    step as ⟨e_v615, he_v615⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s82 e_v615 (by rw [he_v615]; rfl) h_v612 h_v614 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v615, s83, hinv83, h_v615⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 dropping h_v612 h_v614 he_v615 e_v615 v612 v614
                    ite_done hinv83 hG with (eo_ite_true_rep _ hx_612 h_v615)
                  · ite_branch hbv_612
                    step as ⟨e_v616, he_v616⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v616 (by rw [he_v616]; exact empty_args) hinv79 h64 as ⟨v616, s80, hinv80, h_v616⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 dropping he_v616 e_v616
                    step as ⟨e_v617, he_v617⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s80 e_v617 (by rw [he_v617]; rfl) h_v616 h_v4 hinv80 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v617, s81, hinv81, h_v617⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 dropping h_v616 he_v617 e_v617 v616
                    ite_done hinv81 hG with (eo_ite_false_rep _ hx_612 h_v617)
                  · ite_branch hbv_612
                    ite_stuck hinv79 hG with hx_612)
                store_step with h_ite_v618 as ⟨v618, s80, hinv80, h_v618⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 dropping h_ite_v618
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by scalar_tac) hinv80 h64 as ⟨v619, s81, hinv81, h_v619⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v611 h_v618 dropping
                step as ⟨e_v620, he_v620⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s81 e_v620 (by rw [he_v620]; rfl) h_v611 h_v618 h_v619 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v620, s82, hinv82, h_v620⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping h_v611 h_v618 h_v619 he_v620 e_v620 v611 v618 v619
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s82 1#u32 (1) (by scalar_tac) hinv82 h64 as ⟨v621, s83, hinv83, h_v621⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 dropping
                step as ⟨e_v622, he_v622⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v622 (by rw [he_v622]; exact empty_args) hinv83 h64 as ⟨v622, s84, hinv84, h_v622⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 dropping he_v622 e_v622
                have h_ite_v629 := (show if_62_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_62_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s84
                  rcases Store.boolean_value_term h_a0 with ⟨hx_623, hbv_623⟩ | ⟨hx_623, hbv_623⟩ | ⟨hx_623, hbv_623⟩
                  · ite_branch hbv_623
                    step as ⟨e_v623, he_v623⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v623 (by rw [he_v623]; exact empty_args) hinv84 h64 as ⟨v623, s85, hinv85, h_v623⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 dropping he_v623 e_v623
                    step as ⟨e_v624, he_v624⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v624 (by rw [he_v624]; exact empty_args) hinv85 h64 as ⟨v624, s86, hinv86, h_v624⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 h_v623 dropping he_v624 e_v624
                    step as ⟨e_v625, he_v625⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v625 (by rw [he_v625]; rfl) h_v624 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v625, s87, hinv87, h_v625⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 h_v623 dropping h_v624 he_v625 e_v625 v624
                    step as ⟨e_v626, he_v626⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v626 (by rw [he_v626]; rfl) h_v623 h_v625 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v626, s88, hinv88, h_v626⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 dropping h_v623 h_v625 he_v626 e_v626 v623 v625
                    ite_done hinv88 hG with (eo_ite_true_rep _ hx_623 h_v626)
                  · ite_branch hbv_623
                    step as ⟨e_v627, he_v627⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v627 (by rw [he_v627]; exact empty_args) hinv84 h64 as ⟨v627, s85, hinv85, h_v627⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 dropping he_v627 e_v627
                    step as ⟨e_v628, he_v628⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v628 (by rw [he_v628]; rfl) h_v627 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v628, s86, hinv86, h_v628⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 dropping h_v627 he_v628 e_v628 v627
                    ite_done hinv86 hG with (eo_ite_false_rep _ hx_623 h_v628)
                  · ite_branch hbv_623
                    ite_stuck hinv84 hG with hx_623)
                store_step with h_ite_v629 as ⟨v629, s85, hinv85, h_v629⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 dropping h_ite_v629
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v630, s86, hinv86, h_v630⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 h_v622 h_v629 dropping
                step as ⟨e_v631, he_v631⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v631 (by rw [he_v631]; rfl) h_v622 h_v629 h_v630 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v631, s87, hinv87, h_v631⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 dropping h_v622 h_v629 h_v630 he_v631 e_v631 v622 v629 v630
                step as ⟨e_v632, he_v632⟩
                store_step with Store.builtin_spec_len s87 e_v632 (by rw [he_v632]; rfl) h_v631 hinv87 h64 as ⟨v632, s88, hinv88, h_v632⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 h_v620 h_v621 dropping h_v631 he_v632 e_v632 v631
                step as ⟨e_v633, he_v633⟩
                store_step with Store.builtin_spec_extract s88 e_v633 (by rw [he_v633]; rfl) h_v620 h_v621 h_v632 hinv88 h64 as ⟨v633, s89, hinv89, h_v633⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping h_v620 h_v621 h_v632 he_v633 e_v633 v620 v621 v632
                ite_done hinv89 hG with (eo_ite_false_rep _ hx_586 h_v633)
              · ite_branch hbv_586
                ite_stuck hinv78 hG with hx_586)
            store_step with h_ite_v634 as ⟨v634, s79, hinv79, h_v634⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v585 dropping h_ite_v634
            step as ⟨e_v635, he_v635⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s79 e_v635 (by rw [he_v635]; rfl) h_v585 h_v634 hinv79 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v635, s80, hinv80, h_v635⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping h_v585 h_v634 he_v635 e_v635 v585 v634
            store_step with ih.eo__24str_5fflatten s80 v635 _ hinv80 h64 (hG.rem hrem) h_v635 as ⟨v636, s81, hinv81, h_v636⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping h_v635 v635
            ite_done hinv81 hG with (eo_ite_false_rep _ hx_531 h_v636)
          · ite_branch hbv_531
            ite_stuck hinv77 hG with hx_531)
        store_step with h_ite_v637 as ⟨v637, s78, hinv78, h_v637⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping h_ite_v637
        have h_ite_v666 := (show if_68_eo__24eo_5fprog_5fconcat_5fcprop s78 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s78.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_68_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s78
          rcases Store.boolean_value_term h_a0 with ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩ | ⟨hx_638, hbv_638⟩
          · ite_branch hbv_638
            step as ⟨e_v638, he_v638⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v638 (by rw [he_v638]; exact empty_args) hinv78 h64 as ⟨v638, s79, hinv79, h_v638⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping he_v638 e_v638
            step as ⟨e_v639, he_v639⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v639 (by rw [he_v639]; exact empty_args) hinv79 h64 as ⟨v639, s80, hinv80, h_v639⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping he_v639 e_v639
            step as ⟨e_v640, he_v640⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v640 (by rw [he_v640]; exact empty_args) hinv80 h64 as ⟨v640, s81, hinv81, h_v640⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 dropping he_v640 e_v640
            have h_ite_v647 := (show if_66_eo__24eo_5fprog_5fconcat_5fcprop s81 a0 v7 ⦃ r s' => s'.Inv ∧ s81.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_66_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s81
              rcases Store.boolean_value_term h_a0 with ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩ | ⟨hx_641, hbv_641⟩
              · ite_branch hbv_641
                step as ⟨e_v641, he_v641⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v641 (by rw [he_v641]; exact empty_args) hinv81 h64 as ⟨v641, s82, hinv82, h_v641⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping he_v641 e_v641
                step as ⟨e_v642, he_v642⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s82 e_v642 (by rw [he_v642]; exact empty_args) hinv82 h64 as ⟨v642, s83, hinv83, h_v642⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v641 dropping he_v642 e_v642
                step as ⟨e_v643, he_v643⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v643 (by rw [he_v643]; rfl) h_v642 h_v7 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v643, s84, hinv84, h_v643⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v641 dropping h_v642 he_v643 e_v643 v642
                step as ⟨e_v644, he_v644⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s84 e_v644 (by rw [he_v644]; rfl) h_v641 h_v643 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v644, s85, hinv85, h_v644⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_v641 h_v643 he_v644 e_v644 v641 v643
                ite_done hinv85 hG with (eo_ite_true_rep _ hx_641 h_v644)
              · ite_branch hbv_641
                step as ⟨e_v645, he_v645⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v645 (by rw [he_v645]; exact empty_args) hinv81 h64 as ⟨v645, s82, hinv82, h_v645⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping he_v645 e_v645
                step as ⟨e_v646, he_v646⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v646 (by rw [he_v646]; rfl) h_v645 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v646, s83, hinv83, h_v646⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_v645 he_v646 e_v646 v645
                ite_done hinv83 hG with (eo_ite_false_rep _ hx_641 h_v646)
              · ite_branch hbv_641
                ite_stuck hinv81 hG with hx_641)
            store_step with h_ite_v647 as ⟨v647, s82, hinv82, h_v647⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 dropping h_ite_v647
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s82 1#u32 (1) (by scalar_tac) hinv82 h64 as ⟨v648, s83, hinv83, h_v648⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 h_v640 h_v647 dropping
            step as ⟨e_v649, he_v649⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s83 e_v649 (by rw [he_v649]; rfl) h_v640 h_v647 h_v648 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v649, s84, hinv84, h_v649⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 h_v639 dropping h_v640 h_v647 h_v648 he_v649 e_v649 v640 v647 v648
            step as ⟨e_v650, he_v650⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v650 (by rw [he_v650]; rfl) h_v639 h_v649 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v650, s85, hinv85, h_v650⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping h_v639 h_v649 he_v650 e_v650 v639 v649
            store_step with ih.eo__24str_5fflatten s85 v650 _ hinv85 h64 (hG.rem hrem) h_v650 as ⟨v651, s86, hinv86, h_v651⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v638 dropping h_v650 v650
            step as ⟨e_v652, he_v652⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s86 e_v652 (by rw [he_v652]; rfl) h_v638 h_v651 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v652, s87, hinv87, h_v652⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v638 h_v651 he_v652 e_v652 v638 v651
            ite_done hinv87 hG with (eo_ite_true_rep _ hx_638 h_v652)
          · ite_branch hbv_638
            step as ⟨e_v653, he_v653⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s78 e_v653 (by rw [he_v653]; exact empty_args) hinv78 h64 as ⟨v653, s79, hinv79, h_v653⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping he_v653 e_v653
            step as ⟨e_v654, he_v654⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v654 (by rw [he_v654]; exact empty_args) hinv79 h64 as ⟨v654, s80, hinv80, h_v654⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 dropping he_v654 e_v654
            have h_ite_v661 := (show if_67_eo__24eo_5fprog_5fconcat_5fcprop s80 a0 v7 ⦃ r s' => s'.Inv ∧ s80.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_67_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s80
              rcases Store.boolean_value_term h_a0 with ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩ | ⟨hx_655, hbv_655⟩
              · ite_branch hbv_655
                step as ⟨e_v655, he_v655⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v655 (by rw [he_v655]; exact empty_args) hinv80 h64 as ⟨v655, s81, hinv81, h_v655⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping he_v655 e_v655
                step as ⟨e_v656, he_v656⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v656 (by rw [he_v656]; exact empty_args) hinv81 h64 as ⟨v656, s82, hinv82, h_v656⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v655 dropping he_v656 e_v656
                step as ⟨e_v657, he_v657⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v657 (by rw [he_v657]; rfl) h_v656 h_v7 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v657, s83, hinv83, h_v657⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v655 dropping h_v656 he_v657 e_v657 v656
                step as ⟨e_v658, he_v658⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v658 (by rw [he_v658]; rfl) h_v655 h_v657 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v658, s84, hinv84, h_v658⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_v655 h_v657 he_v658 e_v658 v655 v657
                ite_done hinv84 hG with (eo_ite_true_rep _ hx_655 h_v658)
              · ite_branch hbv_655
                step as ⟨e_v659, he_v659⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v659 (by rw [he_v659]; exact empty_args) hinv80 h64 as ⟨v659, s81, hinv81, h_v659⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping he_v659 e_v659
                step as ⟨e_v660, he_v660⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v660 (by rw [he_v660]; rfl) h_v659 h_v7 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v660, s82, hinv82, h_v660⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_v659 he_v660 e_v660 v659
                ite_done hinv82 hG with (eo_ite_false_rep _ hx_655 h_v660)
              · ite_branch hbv_655
                ite_stuck hinv80 hG with hx_655)
            store_step with h_ite_v661 as ⟨v661, s81, hinv81, h_v661⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 dropping h_ite_v661
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by scalar_tac) hinv81 h64 as ⟨v662, s82, hinv82, h_v662⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 h_v654 h_v661 dropping
            step as ⟨e_v663, he_v663⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s82 e_v663 (by rw [he_v663]; rfl) h_v654 h_v661 h_v662 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v663, s83, hinv83, h_v663⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 h_v653 dropping h_v654 h_v661 h_v662 he_v663 e_v663 v654 v661 v662
            step as ⟨e_v664, he_v664⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v664 (by rw [he_v664]; rfl) h_v653 h_v663 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v664, s84, hinv84, h_v664⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v653 h_v663 he_v664 e_v664 v653 v663
            store_step with ih.eo__24str_5fflatten s84 v664 _ hinv84 h64 (hG.rem hrem) h_v664 as ⟨v665, s85, hinv85, h_v665⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_v664 v664
            ite_done hinv85 hG with (eo_ite_false_rep _ hx_638 h_v665)
          · ite_branch hbv_638
            ite_stuck hinv78 hG with hx_638)
        store_step with h_ite_v666 as ⟨v666, s79, hinv79, h_v666⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 h_v637 dropping h_ite_v666
        store_step with ih.eo__24str_5foverlap_5frec s79 v637 v666 _ _ hinv79 h64 (hG.rem hrem) h_v637 h_v666 as ⟨v667, s80, hinv80, h_v667⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 h_v530 dropping h_v637 h_v666 v637 v666
        step as ⟨e_v668, he_v668⟩
        store_step with Store.builtin_spec_add s80 e_v668 (by rw [he_v668]; rfl) h_v530 h_v667 hinv80 h64 as ⟨v668, s81, hinv81, h_v668⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 h_v529 dropping h_v530 h_v667 he_v668 e_v668 v530 v667
        store_step with Store.apply_mk_rep s81 v529 v668 _ _ hinv81 h64 h_v529 h_v668 as ⟨v669, s82, hinv82, h_v669⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v362 dropping h_v529 h_v668 v529 v668
        store_step with Store.apply_mk_rep s82 v362 v669 _ _ hinv82 h64 h_v362 h_v669 as ⟨v670, s83, hinv83, h_v670⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 dropping h_v362 h_v669 v362 v669
        step as ⟨e_v671, he_v671⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v671 (by rw [he_v671]; exact empty_args) hinv83 h64 as ⟨v671, s84, hinv84, h_v671⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 dropping he_v671 e_v671
        step as ⟨e_v672, he_v672⟩
        store_step with CtorSpec.eo__40purify.construct s84 e_v672 (by rw [he_v672]; exact empty_args) hinv84 h64 as ⟨v672, s85, hinv85, h_v672⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 dropping he_v672 e_v672
        step as ⟨e_v673, he_v673⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s85 e_v673 (by rw [he_v673]; exact empty_args) hinv85 h64 as ⟨v673, s86, hinv86, h_v673⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 dropping he_v673 e_v673
        store_step with Store.apply_rep s86 v673 v24 _ _ hinv86 h64 h_v673 h_v24 (by ns_tac) (by ns_tac) as ⟨v674, s87, hinv87, h_v674⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 dropping h_v673 v673
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s87 0#u32 (0) (by scalar_tac) hinv87 h64 as ⟨v675, s88, hinv88, h_v675⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v674 dropping
        store_step with Store.apply_rep s88 v674 v675 _ _ hinv88 h64 h_v674 h_v675 (by ns_tac) (by ns_tac) as ⟨v676, s89, hinv89, h_v676⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 dropping h_v674 h_v675 v674 v675
        step as ⟨e_v677, he_v677⟩
        store_step with CtorSpec.eo__2d.construct s89 e_v677 (by rw [he_v677]; exact empty_args) hinv89 h64 as ⟨v677, s90, hinv90, h_v677⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 dropping he_v677 e_v677
        step as ⟨e_v678, he_v678⟩
        store_step with CtorSpec.eo_str_2elen.construct s90 e_v678 (by rw [he_v678]; exact empty_args) hinv90 h64 as ⟨v678, s91, hinv91, h_v678⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v677 dropping he_v678 e_v678
        store_step with Store.apply_rep s91 v678 v24 _ _ hinv91 h64 h_v678 h_v24 (by ns_tac) (by ns_tac) as ⟨v679, s92, hinv92, h_v679⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v677 dropping h_v678 v678
        store_step with Store.apply_rep s92 v677 v679 _ _ hinv92 h64 h_v677 h_v679 (by ns_tac) (by ns_tac) as ⟨v680, s93, hinv93, h_v680⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 dropping h_v677 h_v679 v677 v679
        step as ⟨e_v681, he_v681⟩
        store_step with CtorSpec.eo_str_2elen.construct s93 e_v681 (by rw [he_v681]; exact empty_args) hinv93 h64 as ⟨v681, s94, hinv94, h_v681⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 dropping he_v681 e_v681
        step as ⟨e_v682, he_v682⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s94 e_v682 (by rw [he_v682]; exact empty_args) hinv94 h64 as ⟨v682, s95, hinv95, h_v682⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping he_v682 e_v682
        step as ⟨e_v683, he_v683⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s95 e_v683 (by rw [he_v683]; exact empty_args) hinv95 h64 as ⟨v683, s96, hinv96, h_v683⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 dropping he_v683 e_v683
        have h_ite_v690 := (show if_69_eo__24eo_5fprog_5fconcat_5fcprop s96 a0 v4 ⦃ r s' => s'.Inv ∧ s96.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_69_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s96
          rcases Store.boolean_value_term h_a0 with ⟨hx_684, hbv_684⟩ | ⟨hx_684, hbv_684⟩ | ⟨hx_684, hbv_684⟩
          · ite_branch hbv_684
            step as ⟨e_v684, he_v684⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s96 e_v684 (by rw [he_v684]; exact empty_args) hinv96 h64 as ⟨v684, s97, hinv97, h_v684⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping he_v684 e_v684
            step as ⟨e_v685, he_v685⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s97 e_v685 (by rw [he_v685]; exact empty_args) hinv97 h64 as ⟨v685, s98, hinv98, h_v685⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 h_v684 dropping he_v685 e_v685
            step as ⟨e_v686, he_v686⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s98 e_v686 (by rw [he_v686]; rfl) h_v685 h_v4 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v686, s99, hinv99, h_v686⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 h_v684 dropping h_v685 he_v686 e_v686 v685
            step as ⟨e_v687, he_v687⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s99 e_v687 (by rw [he_v687]; rfl) h_v684 h_v686 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v687, s100, hinv100, h_v687⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping h_v684 h_v686 he_v687 e_v687 v684 v686
            ite_done hinv100 hG with (eo_ite_true_rep _ hx_684 h_v687)
          · ite_branch hbv_684
            step as ⟨e_v688, he_v688⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s96 e_v688 (by rw [he_v688]; exact empty_args) hinv96 h64 as ⟨v688, s97, hinv97, h_v688⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping he_v688 e_v688
            step as ⟨e_v689, he_v689⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s97 e_v689 (by rw [he_v689]; rfl) h_v688 h_v4 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v689, s98, hinv98, h_v689⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping h_v688 he_v689 e_v689 v688
            ite_done hinv98 hG with (eo_ite_false_rep _ hx_684 h_v689)
          · ite_branch hbv_684
            ite_stuck hinv96 hG with hx_684)
        store_step with h_ite_v690 as ⟨v690, s97, hinv97, h_v690⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 dropping h_ite_v690
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s97 0#u32 (0) (by scalar_tac) hinv97 h64 as ⟨v691, s98, hinv98, h_v691⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 h_v683 h_v690 dropping
        step as ⟨e_v692, he_v692⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s98 e_v692 (by rw [he_v692]; rfl) h_v683 h_v690 h_v691 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v692, s99, hinv99, h_v692⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v682 dropping h_v683 h_v690 h_v691 he_v692 hinv98 e_v692 s98 v683 v690 v691
        store_step with Store.apply_mk_rep s99 v682 v692 _ _ hinv99 h64 h_v682 h_v692 as ⟨v693, s100, hinv100, h_v693⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v682 h_v692 hinv99 s99 v682 v692
        step as ⟨e_v694, he_v694⟩
        store_step with CtorSpec.eo__2d.construct s100 e_v694 (by rw [he_v694]; exact empty_args) hinv100 h64 as ⟨v694, s101, hinv101, h_v694⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping he_v694 hinv100 e_v694 s100
        step as ⟨e_v695, he_v695⟩
        store_step with CtorSpec.eo_str_2elen.construct s101 e_v695 (by rw [he_v695]; exact empty_args) hinv101 h64 as ⟨v695, s102, hinv102, h_v695⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 dropping he_v695 hinv101 e_v695 s101
        step as ⟨e_v696, he_v696⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s102 e_v696 (by rw [he_v696]; exact empty_args) hinv102 h64 as ⟨v696, s103, hinv103, h_v696⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 dropping he_v696 hinv102 e_v696 s102
        have h_ite_v703 := (show if_70_eo__24eo_5fprog_5fconcat_5fcprop s103 a0 v4 ⦃ r s' => s'.Inv ∧ s103.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_70_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s103
          rcases Store.boolean_value_term h_a0 with ⟨hx_697, hbv_697⟩ | ⟨hx_697, hbv_697⟩ | ⟨hx_697, hbv_697⟩
          · ite_branch hbv_697
            step as ⟨e_v697, he_v697⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s103 e_v697 (by rw [he_v697]; exact empty_args) hinv103 h64 as ⟨v697, s104, hinv104, h_v697⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping he_v697 e_v697
            step as ⟨e_v698, he_v698⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s104 e_v698 (by rw [he_v698]; exact empty_args) hinv104 h64 as ⟨v698, s105, hinv105, h_v698⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 h_v697 dropping he_v698 e_v698
            step as ⟨e_v699, he_v699⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s105 e_v699 (by rw [he_v699]; rfl) h_v698 h_v4 hinv105 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v699, s106, hinv106, h_v699⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 h_v697 dropping h_v698 he_v699 e_v699 v698
            step as ⟨e_v700, he_v700⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s106 e_v700 (by rw [he_v700]; rfl) h_v697 h_v699 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v700, s107, hinv107, h_v700⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping h_v697 h_v699 he_v700 e_v700 v697 v699
            ite_done hinv107 hG with (eo_ite_true_rep _ hx_697 h_v700)
          · ite_branch hbv_697
            step as ⟨e_v701, he_v701⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s103 e_v701 (by rw [he_v701]; exact empty_args) hinv103 h64 as ⟨v701, s104, hinv104, h_v701⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping he_v701 e_v701
            step as ⟨e_v702, he_v702⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s104 e_v702 (by rw [he_v702]; rfl) h_v701 h_v4 hinv104 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v702, s105, hinv105, h_v702⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping h_v701 he_v702 e_v702 v701
            ite_done hinv105 hG with (eo_ite_false_rep _ hx_697 h_v702)
          · ite_branch hbv_697
            ite_stuck hinv103 hG with hx_697)
        store_step with h_ite_v703 as ⟨v703, s104, hinv104, h_v703⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 dropping h_ite_v703 hinv103 s103
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s104 0#u32 (0) (by scalar_tac) hinv104 h64 as ⟨v704, s105, hinv105, h_v704⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 h_v696 h_v703 dropping hinv104 s104
        step as ⟨e_v705, he_v705⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s105 e_v705 (by rw [he_v705]; rfl) h_v696 h_v703 h_v704 hinv105 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v705, s106, hinv106, h_v705⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 h_v695 dropping h_v696 h_v703 h_v704 he_v705 hinv105 e_v705 s105 v696 v703 v704
        store_step with Store.apply_mk_rep s106 v695 v705 _ _ hinv106 h64 h_v695 h_v705 as ⟨v706, s107, hinv107, h_v706⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v694 dropping h_v695 h_v705 hinv106 s106 v695 v705
        store_step with Store.apply_mk_rep s107 v694 v706 _ _ hinv107 h64 h_v694 h_v706 as ⟨v707, s108, hinv108, h_v707⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping h_v694 h_v706 hinv107 s107 v694 v706
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s108 1#u32 (1) (by scalar_tac) hinv108 h64 as ⟨v708, s109, hinv109, h_v708⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 dropping hinv108 s108
        have h_ite_v815 := (show if_83_eo__24eo_5fprog_5fconcat_5fcprop s109 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s109.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_83_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s109
          rcases Store.boolean_value_term h_a0 with ⟨hx_709, hbv_709⟩ | ⟨hx_709, hbv_709⟩ | ⟨hx_709, hbv_709⟩
          · ite_branch hbv_709
            step as ⟨e_v709, he_v709⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s109 e_v709 (by rw [he_v709]; exact empty_args) hinv109 h64 as ⟨v709, s110, hinv110, h_v709⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping he_v709 e_v709
            step as ⟨e_v710, he_v710⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s110 e_v710 (by rw [he_v710]; exact empty_args) hinv110 h64 as ⟨v710, s111, hinv111, h_v710⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 dropping he_v710 e_v710
            have h_ite_v759 := (show if_76_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_76_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s111
              rcases Store.boolean_value_term h_a0 with ⟨hx_711, hbv_711⟩ | ⟨hx_711, hbv_711⟩ | ⟨hx_711, hbv_711⟩
              · ite_branch hbv_711
                step as ⟨e_v711, he_v711⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v711 (by rw [he_v711]; exact empty_args) hinv111 h64 as ⟨v711, s112, hinv112, h_v711⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping he_v711 e_v711
                have h_ite_v718 := (show if_71_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v4 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_71_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s112
                  rcases Store.boolean_value_term h_a0 with ⟨hx_712, hbv_712⟩ | ⟨hx_712, hbv_712⟩ | ⟨hx_712, hbv_712⟩
                  · ite_branch hbv_712
                    step as ⟨e_v712, he_v712⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v712 (by rw [he_v712]; exact empty_args) hinv112 h64 as ⟨v712, s113, hinv113, h_v712⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 dropping he_v712 e_v712
                    step as ⟨e_v713, he_v713⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v713 (by rw [he_v713]; exact empty_args) hinv113 h64 as ⟨v713, s114, hinv114, h_v713⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 h_v712 dropping he_v713 e_v713
                    step as ⟨e_v714, he_v714⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v714 (by rw [he_v714]; rfl) h_v713 h_v4 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v714, s115, hinv115, h_v714⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 h_v712 dropping h_v713 he_v714 e_v714 v713
                    step as ⟨e_v715, he_v715⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v715 (by rw [he_v715]; rfl) h_v712 h_v714 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v715, s116, hinv116, h_v715⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 dropping h_v712 h_v714 he_v715 e_v715 v712 v714
                    ite_done hinv116 hG with (eo_ite_true_rep _ hx_712 h_v715)
                  · ite_branch hbv_712
                    step as ⟨e_v716, he_v716⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v716 (by rw [he_v716]; exact empty_args) hinv112 h64 as ⟨v716, s113, hinv113, h_v716⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 dropping he_v716 e_v716
                    step as ⟨e_v717, he_v717⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v717 (by rw [he_v717]; rfl) h_v716 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v717, s114, hinv114, h_v717⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 dropping h_v716 he_v717 e_v717 v716
                    ite_done hinv114 hG with (eo_ite_false_rep _ hx_712 h_v717)
                  · ite_branch hbv_712
                    ite_stuck hinv112 hG with hx_712)
                store_step with h_ite_v718 as ⟨v718, s113, hinv113, h_v718⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 dropping h_ite_v718
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s113 0#u32 (0) (by scalar_tac) hinv113 h64 as ⟨v719, s114, hinv114, h_v719⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v711 h_v718 dropping
                step as ⟨e_v720, he_v720⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v720 (by rw [he_v720]; rfl) h_v711 h_v718 h_v719 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v720, s115, hinv115, h_v720⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping h_v711 h_v718 h_v719 he_v720 e_v720 v711 v718 v719
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s115 0#u32 (0) (by scalar_tac) hinv115 h64 as ⟨v721, s116, hinv116, h_v721⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 dropping
                step as ⟨e_v722, he_v722⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v722 (by rw [he_v722]; exact empty_args) hinv116 h64 as ⟨v722, s117, hinv117, h_v722⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 dropping he_v722 e_v722
                have h_ite_v729 := (show if_72_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_72_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s117
                  rcases Store.boolean_value_term h_a0 with ⟨hx_723, hbv_723⟩ | ⟨hx_723, hbv_723⟩ | ⟨hx_723, hbv_723⟩
                  · ite_branch hbv_723
                    step as ⟨e_v723, he_v723⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v723 (by rw [he_v723]; exact empty_args) hinv117 h64 as ⟨v723, s118, hinv118, h_v723⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 dropping he_v723 e_v723
                    step as ⟨e_v724, he_v724⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v724 (by rw [he_v724]; exact empty_args) hinv118 h64 as ⟨v724, s119, hinv119, h_v724⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 h_v723 dropping he_v724 e_v724
                    step as ⟨e_v725, he_v725⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v725 (by rw [he_v725]; rfl) h_v724 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v725, s120, hinv120, h_v725⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 h_v723 dropping h_v724 he_v725 e_v725 v724
                    step as ⟨e_v726, he_v726⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v726 (by rw [he_v726]; rfl) h_v723 h_v725 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v726, s121, hinv121, h_v726⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_v723 h_v725 he_v726 e_v726 v723 v725
                    ite_done hinv121 hG with (eo_ite_true_rep _ hx_723 h_v726)
                  · ite_branch hbv_723
                    step as ⟨e_v727, he_v727⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v727 (by rw [he_v727]; exact empty_args) hinv117 h64 as ⟨v727, s118, hinv118, h_v727⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 dropping he_v727 e_v727
                    step as ⟨e_v728, he_v728⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v728 (by rw [he_v728]; rfl) h_v727 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v728, s119, hinv119, h_v728⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_v727 he_v728 e_v728 v727
                    ite_done hinv119 hG with (eo_ite_false_rep _ hx_723 h_v728)
                  · ite_branch hbv_723
                    ite_stuck hinv117 hG with hx_723)
                store_step with h_ite_v729 as ⟨v729, s118, hinv118, h_v729⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 dropping h_ite_v729
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s118 0#u32 (0) (by scalar_tac) hinv118 h64 as ⟨v730, s119, hinv119, h_v730⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v722 h_v729 dropping
                step as ⟨e_v731, he_v731⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s119 e_v731 (by rw [he_v731]; rfl) h_v722 h_v729 h_v730 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v731, s120, hinv120, h_v731⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 dropping h_v722 h_v729 h_v730 he_v731 e_v731 v722 v729 v730
                step as ⟨e_v732, he_v732⟩
                store_step with Store.builtin_spec_len s120 e_v732 (by rw [he_v732]; rfl) h_v731 hinv120 h64 as ⟨v732, s121, hinv121, h_v732⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 dropping h_v731 he_v732 e_v732 v731
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s121 2#u32 (-2) (by scalar_tac) hinv121 h64 as ⟨v733, s122, hinv122, h_v733⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 h_v732 dropping
                step as ⟨e_v734, he_v734⟩
                store_step with Store.builtin_spec_add s122 e_v734 (by rw [he_v734]; rfl) h_v732 h_v733 hinv122 h64 as ⟨v734, s123, hinv123, h_v734⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v720 h_v721 dropping h_v732 h_v733 he_v734 e_v734 v732 v733
                step as ⟨e_v735, he_v735⟩
                store_step with Store.builtin_spec_extract s123 e_v735 (by rw [he_v735]; rfl) h_v720 h_v721 h_v734 hinv123 h64 as ⟨v735, s124, hinv124, h_v735⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping h_v720 h_v721 h_v734 he_v735 e_v735 v720 v721 v734
                ite_done hinv124 hG with (eo_ite_true_rep _ hx_711 h_v735)
              · ite_branch hbv_711
                step as ⟨e_v736, he_v736⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v736 (by rw [he_v736]; exact empty_args) hinv111 h64 as ⟨v736, s112, hinv112, h_v736⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping he_v736 e_v736
                have h_ite_v743 := (show if_73_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v4 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_73_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s112
                  rcases Store.boolean_value_term h_a0 with ⟨hx_737, hbv_737⟩ | ⟨hx_737, hbv_737⟩ | ⟨hx_737, hbv_737⟩
                  · ite_branch hbv_737
                    step as ⟨e_v737, he_v737⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v737 (by rw [he_v737]; exact empty_args) hinv112 h64 as ⟨v737, s113, hinv113, h_v737⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 dropping he_v737 e_v737
                    step as ⟨e_v738, he_v738⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v738 (by rw [he_v738]; exact empty_args) hinv113 h64 as ⟨v738, s114, hinv114, h_v738⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 h_v737 dropping he_v738 e_v738
                    step as ⟨e_v739, he_v739⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v739 (by rw [he_v739]; rfl) h_v738 h_v4 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v739, s115, hinv115, h_v739⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 h_v737 dropping h_v738 he_v739 e_v739 v738
                    step as ⟨e_v740, he_v740⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v740 (by rw [he_v740]; rfl) h_v737 h_v739 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v740, s116, hinv116, h_v740⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 dropping h_v737 h_v739 he_v740 e_v740 v737 v739
                    ite_done hinv116 hG with (eo_ite_true_rep _ hx_737 h_v740)
                  · ite_branch hbv_737
                    step as ⟨e_v741, he_v741⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v741 (by rw [he_v741]; exact empty_args) hinv112 h64 as ⟨v741, s113, hinv113, h_v741⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 dropping he_v741 e_v741
                    step as ⟨e_v742, he_v742⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v742 (by rw [he_v742]; rfl) h_v741 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v742, s114, hinv114, h_v742⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 dropping h_v741 he_v742 e_v742 v741
                    ite_done hinv114 hG with (eo_ite_false_rep _ hx_737 h_v742)
                  · ite_branch hbv_737
                    ite_stuck hinv112 hG with hx_737)
                store_step with h_ite_v743 as ⟨v743, s113, hinv113, h_v743⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 dropping h_ite_v743
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s113 0#u32 (0) (by scalar_tac) hinv113 h64 as ⟨v744, s114, hinv114, h_v744⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v736 h_v743 dropping
                step as ⟨e_v745, he_v745⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v745 (by rw [he_v745]; rfl) h_v736 h_v743 h_v744 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v745, s115, hinv115, h_v745⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping h_v736 h_v743 h_v744 he_v745 e_v745 v736 v743 v744
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s115 1#u32 (1) (by scalar_tac) hinv115 h64 as ⟨v746, s116, hinv116, h_v746⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 dropping
                step as ⟨e_v747, he_v747⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v747 (by rw [he_v747]; exact empty_args) hinv116 h64 as ⟨v747, s117, hinv117, h_v747⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 dropping he_v747 e_v747
                have h_ite_v754 := (show if_74_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_74_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s117
                  rcases Store.boolean_value_term h_a0 with ⟨hx_748, hbv_748⟩ | ⟨hx_748, hbv_748⟩ | ⟨hx_748, hbv_748⟩
                  · ite_branch hbv_748
                    step as ⟨e_v748, he_v748⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v748 (by rw [he_v748]; exact empty_args) hinv117 h64 as ⟨v748, s118, hinv118, h_v748⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 dropping he_v748 e_v748
                    step as ⟨e_v749, he_v749⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v749 (by rw [he_v749]; exact empty_args) hinv118 h64 as ⟨v749, s119, hinv119, h_v749⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 h_v748 dropping he_v749 e_v749
                    step as ⟨e_v750, he_v750⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v750 (by rw [he_v750]; rfl) h_v749 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v750, s120, hinv120, h_v750⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 h_v748 dropping h_v749 he_v750 e_v750 v749
                    step as ⟨e_v751, he_v751⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v751 (by rw [he_v751]; rfl) h_v748 h_v750 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v751, s121, hinv121, h_v751⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_v748 h_v750 he_v751 e_v751 v748 v750
                    ite_done hinv121 hG with (eo_ite_true_rep _ hx_748 h_v751)
                  · ite_branch hbv_748
                    step as ⟨e_v752, he_v752⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v752 (by rw [he_v752]; exact empty_args) hinv117 h64 as ⟨v752, s118, hinv118, h_v752⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 dropping he_v752 e_v752
                    step as ⟨e_v753, he_v753⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v753 (by rw [he_v753]; rfl) h_v752 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v753, s119, hinv119, h_v753⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_v752 he_v753 e_v753 v752
                    ite_done hinv119 hG with (eo_ite_false_rep _ hx_748 h_v753)
                  · ite_branch hbv_748
                    ite_stuck hinv117 hG with hx_748)
                store_step with h_ite_v754 as ⟨v754, s118, hinv118, h_v754⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 dropping h_ite_v754
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s118 0#u32 (0) (by scalar_tac) hinv118 h64 as ⟨v755, s119, hinv119, h_v755⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 h_v747 h_v754 dropping
                step as ⟨e_v756, he_v756⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s119 e_v756 (by rw [he_v756]; rfl) h_v747 h_v754 h_v755 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v756, s120, hinv120, h_v756⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 dropping h_v747 h_v754 h_v755 he_v756 e_v756 v747 v754 v755
                step as ⟨e_v757, he_v757⟩
                store_step with Store.builtin_spec_len s120 e_v757 (by rw [he_v757]; rfl) h_v756 hinv120 h64 as ⟨v757, s121, hinv121, h_v757⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 h_v745 h_v746 dropping h_v756 he_v757 e_v757 v756
                step as ⟨e_v758, he_v758⟩
                store_step with Store.builtin_spec_extract s121 e_v758 (by rw [he_v758]; rfl) h_v745 h_v746 h_v757 hinv121 h64 as ⟨v758, s122, hinv122, h_v758⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping h_v745 h_v746 h_v757 he_v758 e_v758 v745 v746 v757
                ite_done hinv122 hG with (eo_ite_false_rep _ hx_711 h_v758)
              · ite_branch hbv_711
                ite_stuck hinv111 hG with hx_711)
            store_step with h_ite_v759 as ⟨v759, s112, hinv112, h_v759⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 h_v710 dropping h_ite_v759
            step as ⟨e_v760, he_v760⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v760 (by rw [he_v760]; rfl) h_v710 h_v759 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v760, s113, hinv113, h_v760⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 dropping h_v710 h_v759 he_v760 e_v760 v710 v759
            store_step with ih.eo__24str_5fflatten s113 v760 _ hinv113 h64 (hG.rem hrem) h_v760 as ⟨v761, s114, hinv114, h_v761⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v709 dropping h_v760 v760
            step as ⟨e_v762, he_v762⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v762 (by rw [he_v762]; rfl) h_v709 h_v761 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v762, s115, hinv115, h_v762⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_v709 h_v761 he_v762 e_v762 v709 v761
            ite_done hinv115 hG with (eo_ite_true_rep _ hx_709 h_v762)
          · ite_branch hbv_709
            step as ⟨e_v763, he_v763⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s109 e_v763 (by rw [he_v763]; exact empty_args) hinv109 h64 as ⟨v763, s110, hinv110, h_v763⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping he_v763 e_v763
            have h_ite_v812 := (show if_82_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_82_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s110
              rcases Store.boolean_value_term h_a0 with ⟨hx_764, hbv_764⟩ | ⟨hx_764, hbv_764⟩ | ⟨hx_764, hbv_764⟩
              · ite_branch hbv_764
                step as ⟨e_v764, he_v764⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s110 e_v764 (by rw [he_v764]; exact empty_args) hinv110 h64 as ⟨v764, s111, hinv111, h_v764⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping he_v764 e_v764
                have h_ite_v771 := (show if_77_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_77_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s111
                  rcases Store.boolean_value_term h_a0 with ⟨hx_765, hbv_765⟩ | ⟨hx_765, hbv_765⟩ | ⟨hx_765, hbv_765⟩
                  · ite_branch hbv_765
                    step as ⟨e_v765, he_v765⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v765 (by rw [he_v765]; exact empty_args) hinv111 h64 as ⟨v765, s112, hinv112, h_v765⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 dropping he_v765 e_v765
                    step as ⟨e_v766, he_v766⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v766 (by rw [he_v766]; exact empty_args) hinv112 h64 as ⟨v766, s113, hinv113, h_v766⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 h_v765 dropping he_v766 e_v766
                    step as ⟨e_v767, he_v767⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v767 (by rw [he_v767]; rfl) h_v766 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v767, s114, hinv114, h_v767⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 h_v765 dropping h_v766 he_v767 e_v767 v766
                    step as ⟨e_v768, he_v768⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v768 (by rw [he_v768]; rfl) h_v765 h_v767 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v768, s115, hinv115, h_v768⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 dropping h_v765 h_v767 he_v768 e_v768 v765 v767
                    ite_done hinv115 hG with (eo_ite_true_rep _ hx_765 h_v768)
                  · ite_branch hbv_765
                    step as ⟨e_v769, he_v769⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v769 (by rw [he_v769]; exact empty_args) hinv111 h64 as ⟨v769, s112, hinv112, h_v769⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 dropping he_v769 e_v769
                    step as ⟨e_v770, he_v770⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v770 (by rw [he_v770]; rfl) h_v769 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v770, s113, hinv113, h_v770⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 dropping h_v769 he_v770 e_v770 v769
                    ite_done hinv113 hG with (eo_ite_false_rep _ hx_765 h_v770)
                  · ite_branch hbv_765
                    ite_stuck hinv111 hG with hx_765)
                store_step with h_ite_v771 as ⟨v771, s112, hinv112, h_v771⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 dropping h_ite_v771
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by scalar_tac) hinv112 h64 as ⟨v772, s113, hinv113, h_v772⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v764 h_v771 dropping
                step as ⟨e_v773, he_v773⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s113 e_v773 (by rw [he_v773]; rfl) h_v764 h_v771 h_v772 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v773, s114, hinv114, h_v773⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping h_v764 h_v771 h_v772 he_v773 e_v773 v764 v771 v772
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s114 0#u32 (0) (by scalar_tac) hinv114 h64 as ⟨v774, s115, hinv115, h_v774⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 dropping
                step as ⟨e_v775, he_v775⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s115 e_v775 (by rw [he_v775]; exact empty_args) hinv115 h64 as ⟨v775, s116, hinv116, h_v775⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 dropping he_v775 e_v775
                have h_ite_v782 := (show if_78_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_78_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s116
                  rcases Store.boolean_value_term h_a0 with ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩ | ⟨hx_776, hbv_776⟩
                  · ite_branch hbv_776
                    step as ⟨e_v776, he_v776⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v776 (by rw [he_v776]; exact empty_args) hinv116 h64 as ⟨v776, s117, hinv117, h_v776⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 dropping he_v776 e_v776
                    step as ⟨e_v777, he_v777⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v777 (by rw [he_v777]; exact empty_args) hinv117 h64 as ⟨v777, s118, hinv118, h_v777⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 h_v776 dropping he_v777 e_v777
                    step as ⟨e_v778, he_v778⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v778 (by rw [he_v778]; rfl) h_v777 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v778, s119, hinv119, h_v778⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 h_v776 dropping h_v777 he_v778 e_v778 v777
                    step as ⟨e_v779, he_v779⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v779 (by rw [he_v779]; rfl) h_v776 h_v778 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v779, s120, hinv120, h_v779⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 dropping h_v776 h_v778 he_v779 e_v779 v776 v778
                    ite_done hinv120 hG with (eo_ite_true_rep _ hx_776 h_v779)
                  · ite_branch hbv_776
                    step as ⟨e_v780, he_v780⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v780 (by rw [he_v780]; exact empty_args) hinv116 h64 as ⟨v780, s117, hinv117, h_v780⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 dropping he_v780 e_v780
                    step as ⟨e_v781, he_v781⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v781 (by rw [he_v781]; rfl) h_v780 h_v4 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v781, s118, hinv118, h_v781⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 dropping h_v780 he_v781 e_v781 v780
                    ite_done hinv118 hG with (eo_ite_false_rep _ hx_776 h_v781)
                  · ite_branch hbv_776
                    ite_stuck hinv116 hG with hx_776)
                store_step with h_ite_v782 as ⟨v782, s117, hinv117, h_v782⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 dropping h_ite_v782
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s117 0#u32 (0) (by scalar_tac) hinv117 h64 as ⟨v783, s118, hinv118, h_v783⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v775 h_v782 dropping
                step as ⟨e_v784, he_v784⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s118 e_v784 (by rw [he_v784]; rfl) h_v775 h_v782 h_v783 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v784, s119, hinv119, h_v784⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 dropping h_v775 h_v782 h_v783 he_v784 e_v784 v775 v782 v783
                step as ⟨e_v785, he_v785⟩
                store_step with Store.builtin_spec_len s119 e_v785 (by rw [he_v785]; rfl) h_v784 hinv119 h64 as ⟨v785, s120, hinv120, h_v785⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 dropping h_v784 he_v785 e_v785 v784
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s120 2#u32 (-2) (by scalar_tac) hinv120 h64 as ⟨v786, s121, hinv121, h_v786⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 h_v785 dropping
                step as ⟨e_v787, he_v787⟩
                store_step with Store.builtin_spec_add s121 e_v787 (by rw [he_v787]; rfl) h_v785 h_v786 hinv121 h64 as ⟨v787, s122, hinv122, h_v787⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v773 h_v774 dropping h_v785 h_v786 he_v787 e_v787 v785 v786
                step as ⟨e_v788, he_v788⟩
                store_step with Store.builtin_spec_extract s122 e_v788 (by rw [he_v788]; rfl) h_v773 h_v774 h_v787 hinv122 h64 as ⟨v788, s123, hinv123, h_v788⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping h_v773 h_v774 h_v787 he_v788 e_v788 v773 v774 v787
                ite_done hinv123 hG with (eo_ite_true_rep _ hx_764 h_v788)
              · ite_branch hbv_764
                step as ⟨e_v789, he_v789⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s110 e_v789 (by rw [he_v789]; exact empty_args) hinv110 h64 as ⟨v789, s111, hinv111, h_v789⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping he_v789 e_v789
                have h_ite_v796 := (show if_79_eo__24eo_5fprog_5fconcat_5fcprop s111 a0 v4 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_79_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s111
                  rcases Store.boolean_value_term h_a0 with ⟨hx_790, hbv_790⟩ | ⟨hx_790, hbv_790⟩ | ⟨hx_790, hbv_790⟩
                  · ite_branch hbv_790
                    step as ⟨e_v790, he_v790⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v790 (by rw [he_v790]; exact empty_args) hinv111 h64 as ⟨v790, s112, hinv112, h_v790⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 dropping he_v790 e_v790
                    step as ⟨e_v791, he_v791⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v791 (by rw [he_v791]; exact empty_args) hinv112 h64 as ⟨v791, s113, hinv113, h_v791⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 h_v790 dropping he_v791 e_v791
                    step as ⟨e_v792, he_v792⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v792 (by rw [he_v792]; rfl) h_v791 h_v4 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v792, s114, hinv114, h_v792⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 h_v790 dropping h_v791 he_v792 e_v792 v791
                    step as ⟨e_v793, he_v793⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s114 e_v793 (by rw [he_v793]; rfl) h_v790 h_v792 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v793, s115, hinv115, h_v793⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 dropping h_v790 h_v792 he_v793 e_v793 v790 v792
                    ite_done hinv115 hG with (eo_ite_true_rep _ hx_790 h_v793)
                  · ite_branch hbv_790
                    step as ⟨e_v794, he_v794⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v794 (by rw [he_v794]; exact empty_args) hinv111 h64 as ⟨v794, s112, hinv112, h_v794⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 dropping he_v794 e_v794
                    step as ⟨e_v795, he_v795⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s112 e_v795 (by rw [he_v795]; rfl) h_v794 h_v4 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v795, s113, hinv113, h_v795⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 dropping h_v794 he_v795 e_v795 v794
                    ite_done hinv113 hG with (eo_ite_false_rep _ hx_790 h_v795)
                  · ite_branch hbv_790
                    ite_stuck hinv111 hG with hx_790)
                store_step with h_ite_v796 as ⟨v796, s112, hinv112, h_v796⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 dropping h_ite_v796
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by scalar_tac) hinv112 h64 as ⟨v797, s113, hinv113, h_v797⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v789 h_v796 dropping
                step as ⟨e_v798, he_v798⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s113 e_v798 (by rw [he_v798]; rfl) h_v789 h_v796 h_v797 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v798, s114, hinv114, h_v798⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping h_v789 h_v796 h_v797 he_v798 e_v798 v789 v796 v797
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s114 1#u32 (1) (by scalar_tac) hinv114 h64 as ⟨v799, s115, hinv115, h_v799⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 dropping
                step as ⟨e_v800, he_v800⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s115 e_v800 (by rw [he_v800]; exact empty_args) hinv115 h64 as ⟨v800, s116, hinv116, h_v800⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 dropping he_v800 e_v800
                have h_ite_v807 := (show if_80_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_80_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s116
                  rcases Store.boolean_value_term h_a0 with ⟨hx_801, hbv_801⟩ | ⟨hx_801, hbv_801⟩ | ⟨hx_801, hbv_801⟩
                  · ite_branch hbv_801
                    step as ⟨e_v801, he_v801⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v801 (by rw [he_v801]; exact empty_args) hinv116 h64 as ⟨v801, s117, hinv117, h_v801⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 dropping he_v801 e_v801
                    step as ⟨e_v802, he_v802⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v802 (by rw [he_v802]; exact empty_args) hinv117 h64 as ⟨v802, s118, hinv118, h_v802⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 h_v801 dropping he_v802 e_v802
                    step as ⟨e_v803, he_v803⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v803 (by rw [he_v803]; rfl) h_v802 h_v4 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v803, s119, hinv119, h_v803⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 h_v801 dropping h_v802 he_v803 e_v803 v802
                    step as ⟨e_v804, he_v804⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v804 (by rw [he_v804]; rfl) h_v801 h_v803 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v804, s120, hinv120, h_v804⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 dropping h_v801 h_v803 he_v804 e_v804 v801 v803
                    ite_done hinv120 hG with (eo_ite_true_rep _ hx_801 h_v804)
                  · ite_branch hbv_801
                    step as ⟨e_v805, he_v805⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v805 (by rw [he_v805]; exact empty_args) hinv116 h64 as ⟨v805, s117, hinv117, h_v805⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 dropping he_v805 e_v805
                    step as ⟨e_v806, he_v806⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v806 (by rw [he_v806]; rfl) h_v805 h_v4 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v806, s118, hinv118, h_v806⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 dropping h_v805 he_v806 e_v806 v805
                    ite_done hinv118 hG with (eo_ite_false_rep _ hx_801 h_v806)
                  · ite_branch hbv_801
                    ite_stuck hinv116 hG with hx_801)
                store_step with h_ite_v807 as ⟨v807, s117, hinv117, h_v807⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 dropping h_ite_v807
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s117 0#u32 (0) (by scalar_tac) hinv117 h64 as ⟨v808, s118, hinv118, h_v808⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 h_v800 h_v807 dropping
                step as ⟨e_v809, he_v809⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s118 e_v809 (by rw [he_v809]; rfl) h_v800 h_v807 h_v808 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v809, s119, hinv119, h_v809⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 dropping h_v800 h_v807 h_v808 he_v809 e_v809 v800 v807 v808
                step as ⟨e_v810, he_v810⟩
                store_step with Store.builtin_spec_len s119 e_v810 (by rw [he_v810]; rfl) h_v809 hinv119 h64 as ⟨v810, s120, hinv120, h_v810⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 h_v798 h_v799 dropping h_v809 he_v810 e_v810 v809
                step as ⟨e_v811, he_v811⟩
                store_step with Store.builtin_spec_extract s120 e_v811 (by rw [he_v811]; rfl) h_v798 h_v799 h_v810 hinv120 h64 as ⟨v811, s121, hinv121, h_v811⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping h_v798 h_v799 h_v810 he_v811 e_v811 v798 v799 v810
                ite_done hinv121 hG with (eo_ite_false_rep _ hx_764 h_v811)
              · ite_branch hbv_764
                ite_stuck hinv110 hG with hx_764)
            store_step with h_ite_v812 as ⟨v812, s111, hinv111, h_v812⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v763 dropping h_ite_v812
            step as ⟨e_v813, he_v813⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s111 e_v813 (by rw [he_v813]; rfl) h_v763 h_v812 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v813, s112, hinv112, h_v813⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_v763 h_v812 he_v813 e_v813 v763 v812
            store_step with ih.eo__24str_5fflatten s112 v813 _ hinv112 h64 (hG.rem hrem) h_v813 as ⟨v814, s113, hinv113, h_v814⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_v813 v813
            ite_done hinv113 hG with (eo_ite_false_rep _ hx_709 h_v814)
          · ite_branch hbv_709
            ite_stuck hinv109 hG with hx_709)
        store_step with h_ite_v815 as ⟨v815, s110, hinv110, h_v815⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_ite_v815 hinv109 s109
        have h_ite_v844 := (show if_86_eo__24eo_5fprog_5fconcat_5fcprop s110 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_86_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s110
          rcases Store.boolean_value_term h_a0 with ⟨hx_816, hbv_816⟩ | ⟨hx_816, hbv_816⟩ | ⟨hx_816, hbv_816⟩
          · ite_branch hbv_816
            step as ⟨e_v816, he_v816⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s110 e_v816 (by rw [he_v816]; exact empty_args) hinv110 h64 as ⟨v816, s111, hinv111, h_v816⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping he_v816 e_v816
            step as ⟨e_v817, he_v817⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v817 (by rw [he_v817]; exact empty_args) hinv111 h64 as ⟨v817, s112, hinv112, h_v817⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 dropping he_v817 e_v817
            step as ⟨e_v818, he_v818⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v818 (by rw [he_v818]; exact empty_args) hinv112 h64 as ⟨v818, s113, hinv113, h_v818⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 dropping he_v818 e_v818
            have h_ite_v825 := (show if_84_eo__24eo_5fprog_5fconcat_5fcprop s113 a0 v7 ⦃ r s' => s'.Inv ∧ s113.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_84_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s113
              rcases Store.boolean_value_term h_a0 with ⟨hx_819, hbv_819⟩ | ⟨hx_819, hbv_819⟩ | ⟨hx_819, hbv_819⟩
              · ite_branch hbv_819
                step as ⟨e_v819, he_v819⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v819 (by rw [he_v819]; exact empty_args) hinv113 h64 as ⟨v819, s114, hinv114, h_v819⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 dropping he_v819 e_v819
                step as ⟨e_v820, he_v820⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s114 e_v820 (by rw [he_v820]; exact empty_args) hinv114 h64 as ⟨v820, s115, hinv115, h_v820⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 h_v819 dropping he_v820 e_v820
                step as ⟨e_v821, he_v821⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v821 (by rw [he_v821]; rfl) h_v820 h_v7 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v821, s116, hinv116, h_v821⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 h_v819 dropping h_v820 he_v821 e_v821 v820
                step as ⟨e_v822, he_v822⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s116 e_v822 (by rw [he_v822]; rfl) h_v819 h_v821 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v822, s117, hinv117, h_v822⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 dropping h_v819 h_v821 he_v822 e_v822 v819 v821
                ite_done hinv117 hG with (eo_ite_true_rep _ hx_819 h_v822)
              · ite_branch hbv_819
                step as ⟨e_v823, he_v823⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v823 (by rw [he_v823]; exact empty_args) hinv113 h64 as ⟨v823, s114, hinv114, h_v823⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 dropping he_v823 e_v823
                step as ⟨e_v824, he_v824⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v824 (by rw [he_v824]; rfl) h_v823 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v824, s115, hinv115, h_v824⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 dropping h_v823 he_v824 e_v824 v823
                ite_done hinv115 hG with (eo_ite_false_rep _ hx_819 h_v824)
              · ite_branch hbv_819
                ite_stuck hinv113 hG with hx_819)
            store_step with h_ite_v825 as ⟨v825, s114, hinv114, h_v825⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 dropping h_ite_v825
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s114 1#u32 (1) (by scalar_tac) hinv114 h64 as ⟨v826, s115, hinv115, h_v826⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 h_v818 h_v825 dropping
            step as ⟨e_v827, he_v827⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s115 e_v827 (by rw [he_v827]; rfl) h_v818 h_v825 h_v826 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v827, s116, hinv116, h_v827⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 h_v817 dropping h_v818 h_v825 h_v826 he_v827 e_v827 v818 v825 v826
            step as ⟨e_v828, he_v828⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v828 (by rw [he_v828]; rfl) h_v817 h_v827 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v828, s117, hinv117, h_v828⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 dropping h_v817 h_v827 he_v828 e_v828 v817 v827
            store_step with ih.eo__24str_5fflatten s117 v828 _ hinv117 h64 (hG.rem hrem) h_v828 as ⟨v829, s118, hinv118, h_v829⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v816 dropping h_v828 v828
            step as ⟨e_v830, he_v830⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v830 (by rw [he_v830]; rfl) h_v816 h_v829 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v830, s119, hinv119, h_v830⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping h_v816 h_v829 he_v830 e_v830 v816 v829
            ite_done hinv119 hG with (eo_ite_true_rep _ hx_816 h_v830)
          · ite_branch hbv_816
            step as ⟨e_v831, he_v831⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s110 e_v831 (by rw [he_v831]; exact empty_args) hinv110 h64 as ⟨v831, s111, hinv111, h_v831⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping he_v831 e_v831
            step as ⟨e_v832, he_v832⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v832 (by rw [he_v832]; exact empty_args) hinv111 h64 as ⟨v832, s112, hinv112, h_v832⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 dropping he_v832 e_v832
            have h_ite_v839 := (show if_85_eo__24eo_5fprog_5fconcat_5fcprop s112 a0 v7 ⦃ r s' => s'.Inv ∧ s112.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_85_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s112
              rcases Store.boolean_value_term h_a0 with ⟨hx_833, hbv_833⟩ | ⟨hx_833, hbv_833⟩ | ⟨hx_833, hbv_833⟩
              · ite_branch hbv_833
                step as ⟨e_v833, he_v833⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v833 (by rw [he_v833]; exact empty_args) hinv112 h64 as ⟨v833, s113, hinv113, h_v833⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 dropping he_v833 e_v833
                step as ⟨e_v834, he_v834⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v834 (by rw [he_v834]; exact empty_args) hinv113 h64 as ⟨v834, s114, hinv114, h_v834⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 h_v833 dropping he_v834 e_v834
                step as ⟨e_v835, he_v835⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s114 e_v835 (by rw [he_v835]; rfl) h_v834 h_v7 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v835, s115, hinv115, h_v835⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 h_v833 dropping h_v834 he_v835 e_v835 v834
                step as ⟨e_v836, he_v836⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s115 e_v836 (by rw [he_v836]; rfl) h_v833 h_v835 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v836, s116, hinv116, h_v836⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 dropping h_v833 h_v835 he_v836 e_v836 v833 v835
                ite_done hinv116 hG with (eo_ite_true_rep _ hx_833 h_v836)
              · ite_branch hbv_833
                step as ⟨e_v837, he_v837⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v837 (by rw [he_v837]; exact empty_args) hinv112 h64 as ⟨v837, s113, hinv113, h_v837⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 dropping he_v837 e_v837
                step as ⟨e_v838, he_v838⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s113 e_v838 (by rw [he_v838]; rfl) h_v837 h_v7 hinv113 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v838, s114, hinv114, h_v838⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 dropping h_v837 he_v838 e_v838 v837
                ite_done hinv114 hG with (eo_ite_false_rep _ hx_833 h_v838)
              · ite_branch hbv_833
                ite_stuck hinv112 hG with hx_833)
            store_step with h_ite_v839 as ⟨v839, s113, hinv113, h_v839⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 dropping h_ite_v839
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by scalar_tac) hinv113 h64 as ⟨v840, s114, hinv114, h_v840⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 h_v832 h_v839 dropping
            step as ⟨e_v841, he_v841⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s114 e_v841 (by rw [he_v841]; rfl) h_v832 h_v839 h_v840 hinv114 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v841, s115, hinv115, h_v841⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 h_v831 dropping h_v832 h_v839 h_v840 he_v841 e_v841 v832 v839 v840
            step as ⟨e_v842, he_v842⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s115 e_v842 (by rw [he_v842]; rfl) h_v831 h_v841 hinv115 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v842, s116, hinv116, h_v842⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping h_v831 h_v841 he_v842 e_v842 v831 v841
            store_step with ih.eo__24str_5fflatten s116 v842 _ hinv116 h64 (hG.rem hrem) h_v842 as ⟨v843, s117, hinv117, h_v843⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping h_v842 v842
            ite_done hinv117 hG with (eo_ite_false_rep _ hx_816 h_v843)
          · ite_branch hbv_816
            ite_stuck hinv110 hG with hx_816)
        store_step with h_ite_v844 as ⟨v844, s111, hinv111, h_v844⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 h_v815 dropping h_ite_v844 hinv110 s110
        store_step with ih.eo__24str_5foverlap_5frec s111 v815 v844 _ _ hinv111 h64 (hG.rem hrem) h_v815 h_v844 as ⟨v845, s112, hinv112, h_v845⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 h_v708 dropping h_v815 h_v844 hinv111 s111 v815 v844
        step as ⟨e_v846, he_v846⟩
        store_step with Store.builtin_spec_add s112 e_v846 (by rw [he_v846]; rfl) h_v708 h_v845 hinv112 h64 as ⟨v846, s113, hinv113, h_v846⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 h_v707 dropping h_v708 h_v845 he_v846 hinv112 e_v846 s112 v708 v845
        store_step with Store.apply_mk_rep s113 v707 v846 _ _ hinv113 h64 h_v707 h_v846 as ⟨v847, s114, hinv114, h_v847⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v693 dropping h_v707 h_v846 hinv113 s113 v707 v846
        store_step with Store.apply_mk_rep s114 v693 v847 _ _ hinv114 h64 h_v693 h_v847 as ⟨v848, s115, hinv115, h_v848⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v693 h_v847 hinv114 s114 v693 v847
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s115 1#u32 (1) (by scalar_tac) hinv115 h64 as ⟨v849, s116, hinv116, h_v849⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 dropping hinv115 s115
        have h_ite_v956 := (show if_99_eo__24eo_5fprog_5fconcat_5fcprop s116 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s116.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_99_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s116
          rcases Store.boolean_value_term h_a0 with ⟨hx_850, hbv_850⟩ | ⟨hx_850, hbv_850⟩ | ⟨hx_850, hbv_850⟩
          · ite_branch hbv_850
            step as ⟨e_v850, he_v850⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v850 (by rw [he_v850]; exact empty_args) hinv116 h64 as ⟨v850, s117, hinv117, h_v850⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping he_v850 e_v850
            step as ⟨e_v851, he_v851⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v851 (by rw [he_v851]; exact empty_args) hinv117 h64 as ⟨v851, s118, hinv118, h_v851⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 dropping he_v851 e_v851
            have h_ite_v900 := (show if_92_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_92_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s118
              rcases Store.boolean_value_term h_a0 with ⟨hx_852, hbv_852⟩ | ⟨hx_852, hbv_852⟩ | ⟨hx_852, hbv_852⟩
              · ite_branch hbv_852
                step as ⟨e_v852, he_v852⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v852 (by rw [he_v852]; exact empty_args) hinv118 h64 as ⟨v852, s119, hinv119, h_v852⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping he_v852 e_v852
                have h_ite_v859 := (show if_87_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v4 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_87_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s119
                  rcases Store.boolean_value_term h_a0 with ⟨hx_853, hbv_853⟩ | ⟨hx_853, hbv_853⟩ | ⟨hx_853, hbv_853⟩
                  · ite_branch hbv_853
                    step as ⟨e_v853, he_v853⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v853 (by rw [he_v853]; exact empty_args) hinv119 h64 as ⟨v853, s120, hinv120, h_v853⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 dropping he_v853 e_v853
                    step as ⟨e_v854, he_v854⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s120 e_v854 (by rw [he_v854]; exact empty_args) hinv120 h64 as ⟨v854, s121, hinv121, h_v854⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 h_v853 dropping he_v854 e_v854
                    step as ⟨e_v855, he_v855⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v855 (by rw [he_v855]; rfl) h_v854 h_v4 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v855, s122, hinv122, h_v855⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 h_v853 dropping h_v854 he_v855 e_v855 v854
                    step as ⟨e_v856, he_v856⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v856 (by rw [he_v856]; rfl) h_v853 h_v855 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v856, s123, hinv123, h_v856⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 dropping h_v853 h_v855 he_v856 e_v856 v853 v855
                    ite_done hinv123 hG with (eo_ite_true_rep _ hx_853 h_v856)
                  · ite_branch hbv_853
                    step as ⟨e_v857, he_v857⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v857 (by rw [he_v857]; exact empty_args) hinv119 h64 as ⟨v857, s120, hinv120, h_v857⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 dropping he_v857 e_v857
                    step as ⟨e_v858, he_v858⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v858 (by rw [he_v858]; rfl) h_v857 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v858, s121, hinv121, h_v858⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 dropping h_v857 he_v858 e_v858 v857
                    ite_done hinv121 hG with (eo_ite_false_rep _ hx_853 h_v858)
                  · ite_branch hbv_853
                    ite_stuck hinv119 hG with hx_853)
                store_step with h_ite_v859 as ⟨v859, s120, hinv120, h_v859⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 dropping h_ite_v859
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v860, s121, hinv121, h_v860⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v852 h_v859 dropping
                step as ⟨e_v861, he_v861⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v861 (by rw [he_v861]; rfl) h_v852 h_v859 h_v860 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v861, s122, hinv122, h_v861⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping h_v852 h_v859 h_v860 he_v861 e_v861 v852 v859 v860
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s122 0#u32 (0) (by scalar_tac) hinv122 h64 as ⟨v862, s123, hinv123, h_v862⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 dropping
                step as ⟨e_v863, he_v863⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v863 (by rw [he_v863]; exact empty_args) hinv123 h64 as ⟨v863, s124, hinv124, h_v863⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 dropping he_v863 e_v863
                have h_ite_v870 := (show if_88_eo__24eo_5fprog_5fconcat_5fcprop s124 a0 v4 ⦃ r s' => s'.Inv ∧ s124.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_88_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s124
                  rcases Store.boolean_value_term h_a0 with ⟨hx_864, hbv_864⟩ | ⟨hx_864, hbv_864⟩ | ⟨hx_864, hbv_864⟩
                  · ite_branch hbv_864
                    step as ⟨e_v864, he_v864⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v864 (by rw [he_v864]; exact empty_args) hinv124 h64 as ⟨v864, s125, hinv125, h_v864⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 dropping he_v864 e_v864
                    step as ⟨e_v865, he_v865⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s125 e_v865 (by rw [he_v865]; exact empty_args) hinv125 h64 as ⟨v865, s126, hinv126, h_v865⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 h_v864 dropping he_v865 e_v865
                    step as ⟨e_v866, he_v866⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s126 e_v866 (by rw [he_v866]; rfl) h_v865 h_v4 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v866, s127, hinv127, h_v866⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 h_v864 dropping h_v865 he_v866 e_v866 v865
                    step as ⟨e_v867, he_v867⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s127 e_v867 (by rw [he_v867]; rfl) h_v864 h_v866 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v867, s128, hinv128, h_v867⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_v864 h_v866 he_v867 e_v867 v864 v866
                    ite_done hinv128 hG with (eo_ite_true_rep _ hx_864 h_v867)
                  · ite_branch hbv_864
                    step as ⟨e_v868, he_v868⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v868 (by rw [he_v868]; exact empty_args) hinv124 h64 as ⟨v868, s125, hinv125, h_v868⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 dropping he_v868 e_v868
                    step as ⟨e_v869, he_v869⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v869 (by rw [he_v869]; rfl) h_v868 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v869, s126, hinv126, h_v869⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_v868 he_v869 e_v869 v868
                    ite_done hinv126 hG with (eo_ite_false_rep _ hx_864 h_v869)
                  · ite_branch hbv_864
                    ite_stuck hinv124 hG with hx_864)
                store_step with h_ite_v870 as ⟨v870, s125, hinv125, h_v870⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 dropping h_ite_v870
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s125 0#u32 (0) (by scalar_tac) hinv125 h64 as ⟨v871, s126, hinv126, h_v871⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v863 h_v870 dropping
                step as ⟨e_v872, he_v872⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s126 e_v872 (by rw [he_v872]; rfl) h_v863 h_v870 h_v871 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v872, s127, hinv127, h_v872⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 dropping h_v863 h_v870 h_v871 he_v872 e_v872 v863 v870 v871
                step as ⟨e_v873, he_v873⟩
                store_step with Store.builtin_spec_len s127 e_v873 (by rw [he_v873]; rfl) h_v872 hinv127 h64 as ⟨v873, s128, hinv128, h_v873⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 dropping h_v872 he_v873 e_v873 v872
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s128 2#u32 (-2) (by scalar_tac) hinv128 h64 as ⟨v874, s129, hinv129, h_v874⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 h_v873 dropping
                step as ⟨e_v875, he_v875⟩
                store_step with Store.builtin_spec_add s129 e_v875 (by rw [he_v875]; rfl) h_v873 h_v874 hinv129 h64 as ⟨v875, s130, hinv130, h_v875⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v861 h_v862 dropping h_v873 h_v874 he_v875 e_v875 v873 v874
                step as ⟨e_v876, he_v876⟩
                store_step with Store.builtin_spec_extract s130 e_v876 (by rw [he_v876]; rfl) h_v861 h_v862 h_v875 hinv130 h64 as ⟨v876, s131, hinv131, h_v876⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping h_v861 h_v862 h_v875 he_v876 e_v876 v861 v862 v875
                ite_done hinv131 hG with (eo_ite_true_rep _ hx_852 h_v876)
              · ite_branch hbv_852
                step as ⟨e_v877, he_v877⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v877 (by rw [he_v877]; exact empty_args) hinv118 h64 as ⟨v877, s119, hinv119, h_v877⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping he_v877 e_v877
                have h_ite_v884 := (show if_89_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v4 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_89_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s119
                  rcases Store.boolean_value_term h_a0 with ⟨hx_878, hbv_878⟩ | ⟨hx_878, hbv_878⟩ | ⟨hx_878, hbv_878⟩
                  · ite_branch hbv_878
                    step as ⟨e_v878, he_v878⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v878 (by rw [he_v878]; exact empty_args) hinv119 h64 as ⟨v878, s120, hinv120, h_v878⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 dropping he_v878 e_v878
                    step as ⟨e_v879, he_v879⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s120 e_v879 (by rw [he_v879]; exact empty_args) hinv120 h64 as ⟨v879, s121, hinv121, h_v879⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 h_v878 dropping he_v879 e_v879
                    step as ⟨e_v880, he_v880⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v880 (by rw [he_v880]; rfl) h_v879 h_v4 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v880, s122, hinv122, h_v880⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 h_v878 dropping h_v879 he_v880 e_v880 v879
                    step as ⟨e_v881, he_v881⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v881 (by rw [he_v881]; rfl) h_v878 h_v880 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v881, s123, hinv123, h_v881⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 dropping h_v878 h_v880 he_v881 e_v881 v878 v880
                    ite_done hinv123 hG with (eo_ite_true_rep _ hx_878 h_v881)
                  · ite_branch hbv_878
                    step as ⟨e_v882, he_v882⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v882 (by rw [he_v882]; exact empty_args) hinv119 h64 as ⟨v882, s120, hinv120, h_v882⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 dropping he_v882 e_v882
                    step as ⟨e_v883, he_v883⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v883 (by rw [he_v883]; rfl) h_v882 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v883, s121, hinv121, h_v883⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 dropping h_v882 he_v883 e_v883 v882
                    ite_done hinv121 hG with (eo_ite_false_rep _ hx_878 h_v883)
                  · ite_branch hbv_878
                    ite_stuck hinv119 hG with hx_878)
                store_step with h_ite_v884 as ⟨v884, s120, hinv120, h_v884⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 dropping h_ite_v884
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v885, s121, hinv121, h_v885⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v877 h_v884 dropping
                step as ⟨e_v886, he_v886⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v886 (by rw [he_v886]; rfl) h_v877 h_v884 h_v885 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v886, s122, hinv122, h_v886⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping h_v877 h_v884 h_v885 he_v886 e_v886 v877 v884 v885
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s122 1#u32 (1) (by scalar_tac) hinv122 h64 as ⟨v887, s123, hinv123, h_v887⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 dropping
                step as ⟨e_v888, he_v888⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v888 (by rw [he_v888]; exact empty_args) hinv123 h64 as ⟨v888, s124, hinv124, h_v888⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 dropping he_v888 e_v888
                have h_ite_v895 := (show if_90_eo__24eo_5fprog_5fconcat_5fcprop s124 a0 v4 ⦃ r s' => s'.Inv ∧ s124.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_90_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s124
                  rcases Store.boolean_value_term h_a0 with ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩ | ⟨hx_889, hbv_889⟩
                  · ite_branch hbv_889
                    step as ⟨e_v889, he_v889⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v889 (by rw [he_v889]; exact empty_args) hinv124 h64 as ⟨v889, s125, hinv125, h_v889⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 dropping he_v889 e_v889
                    step as ⟨e_v890, he_v890⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s125 e_v890 (by rw [he_v890]; exact empty_args) hinv125 h64 as ⟨v890, s126, hinv126, h_v890⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 h_v889 dropping he_v890 e_v890
                    step as ⟨e_v891, he_v891⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s126 e_v891 (by rw [he_v891]; rfl) h_v890 h_v4 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v891, s127, hinv127, h_v891⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 h_v889 dropping h_v890 he_v891 e_v891 v890
                    step as ⟨e_v892, he_v892⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s127 e_v892 (by rw [he_v892]; rfl) h_v889 h_v891 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v892, s128, hinv128, h_v892⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_v889 h_v891 he_v892 e_v892 v889 v891
                    ite_done hinv128 hG with (eo_ite_true_rep _ hx_889 h_v892)
                  · ite_branch hbv_889
                    step as ⟨e_v893, he_v893⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v893 (by rw [he_v893]; exact empty_args) hinv124 h64 as ⟨v893, s125, hinv125, h_v893⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 dropping he_v893 e_v893
                    step as ⟨e_v894, he_v894⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v894 (by rw [he_v894]; rfl) h_v893 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v894, s126, hinv126, h_v894⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_v893 he_v894 e_v894 v893
                    ite_done hinv126 hG with (eo_ite_false_rep _ hx_889 h_v894)
                  · ite_branch hbv_889
                    ite_stuck hinv124 hG with hx_889)
                store_step with h_ite_v895 as ⟨v895, s125, hinv125, h_v895⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 dropping h_ite_v895
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s125 0#u32 (0) (by scalar_tac) hinv125 h64 as ⟨v896, s126, hinv126, h_v896⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 h_v888 h_v895 dropping
                step as ⟨e_v897, he_v897⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s126 e_v897 (by rw [he_v897]; rfl) h_v888 h_v895 h_v896 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v897, s127, hinv127, h_v897⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 dropping h_v888 h_v895 h_v896 he_v897 e_v897 v888 v895 v896
                step as ⟨e_v898, he_v898⟩
                store_step with Store.builtin_spec_len s127 e_v898 (by rw [he_v898]; rfl) h_v897 hinv127 h64 as ⟨v898, s128, hinv128, h_v898⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 h_v886 h_v887 dropping h_v897 he_v898 e_v898 v897
                step as ⟨e_v899, he_v899⟩
                store_step with Store.builtin_spec_extract s128 e_v899 (by rw [he_v899]; rfl) h_v886 h_v887 h_v898 hinv128 h64 as ⟨v899, s129, hinv129, h_v899⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping h_v886 h_v887 h_v898 he_v899 e_v899 v886 v887 v898
                ite_done hinv129 hG with (eo_ite_false_rep _ hx_852 h_v899)
              · ite_branch hbv_852
                ite_stuck hinv118 hG with hx_852)
            store_step with h_ite_v900 as ⟨v900, s119, hinv119, h_v900⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 h_v851 dropping h_ite_v900
            step as ⟨e_v901, he_v901⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v901 (by rw [he_v901]; rfl) h_v851 h_v900 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v901, s120, hinv120, h_v901⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 dropping h_v851 h_v900 he_v901 e_v901 v851 v900
            store_step with ih.eo__24str_5fflatten s120 v901 _ hinv120 h64 (hG.rem hrem) h_v901 as ⟨v902, s121, hinv121, h_v902⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v850 dropping h_v901 v901
            step as ⟨e_v903, he_v903⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v903 (by rw [he_v903]; rfl) h_v850 h_v902 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v903, s122, hinv122, h_v903⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_v850 h_v902 he_v903 e_v903 v850 v902
            ite_done hinv122 hG with (eo_ite_true_rep _ hx_850 h_v903)
          · ite_branch hbv_850
            step as ⟨e_v904, he_v904⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v904 (by rw [he_v904]; exact empty_args) hinv116 h64 as ⟨v904, s117, hinv117, h_v904⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping he_v904 e_v904
            have h_ite_v953 := (show if_98_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_98_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s117
              rcases Store.boolean_value_term h_a0 with ⟨hx_905, hbv_905⟩ | ⟨hx_905, hbv_905⟩ | ⟨hx_905, hbv_905⟩
              · ite_branch hbv_905
                step as ⟨e_v905, he_v905⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v905 (by rw [he_v905]; exact empty_args) hinv117 h64 as ⟨v905, s118, hinv118, h_v905⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping he_v905 e_v905
                have h_ite_v912 := (show if_93_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_93_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s118
                  rcases Store.boolean_value_term h_a0 with ⟨hx_906, hbv_906⟩ | ⟨hx_906, hbv_906⟩ | ⟨hx_906, hbv_906⟩
                  · ite_branch hbv_906
                    step as ⟨e_v906, he_v906⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v906 (by rw [he_v906]; exact empty_args) hinv118 h64 as ⟨v906, s119, hinv119, h_v906⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 dropping he_v906 e_v906
                    step as ⟨e_v907, he_v907⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v907 (by rw [he_v907]; exact empty_args) hinv119 h64 as ⟨v907, s120, hinv120, h_v907⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 h_v906 dropping he_v907 e_v907
                    step as ⟨e_v908, he_v908⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v908 (by rw [he_v908]; rfl) h_v907 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v908, s121, hinv121, h_v908⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 h_v906 dropping h_v907 he_v908 e_v908 v907
                    step as ⟨e_v909, he_v909⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v909 (by rw [he_v909]; rfl) h_v906 h_v908 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v909, s122, hinv122, h_v909⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 dropping h_v906 h_v908 he_v909 e_v909 v906 v908
                    ite_done hinv122 hG with (eo_ite_true_rep _ hx_906 h_v909)
                  · ite_branch hbv_906
                    step as ⟨e_v910, he_v910⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v910 (by rw [he_v910]; exact empty_args) hinv118 h64 as ⟨v910, s119, hinv119, h_v910⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 dropping he_v910 e_v910
                    step as ⟨e_v911, he_v911⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v911 (by rw [he_v911]; rfl) h_v910 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v911, s120, hinv120, h_v911⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 dropping h_v910 he_v911 e_v911 v910
                    ite_done hinv120 hG with (eo_ite_false_rep _ hx_906 h_v911)
                  · ite_branch hbv_906
                    ite_stuck hinv118 hG with hx_906)
                store_step with h_ite_v912 as ⟨v912, s119, hinv119, h_v912⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 dropping h_ite_v912
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s119 0#u32 (0) (by scalar_tac) hinv119 h64 as ⟨v913, s120, hinv120, h_v913⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v905 h_v912 dropping
                step as ⟨e_v914, he_v914⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s120 e_v914 (by rw [he_v914]; rfl) h_v905 h_v912 h_v913 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v914, s121, hinv121, h_v914⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping h_v905 h_v912 h_v913 he_v914 e_v914 v905 v912 v913
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s121 0#u32 (0) (by scalar_tac) hinv121 h64 as ⟨v915, s122, hinv122, h_v915⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 dropping
                step as ⟨e_v916, he_v916⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s122 e_v916 (by rw [he_v916]; exact empty_args) hinv122 h64 as ⟨v916, s123, hinv123, h_v916⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 dropping he_v916 e_v916
                have h_ite_v923 := (show if_94_eo__24eo_5fprog_5fconcat_5fcprop s123 a0 v4 ⦃ r s' => s'.Inv ∧ s123.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_94_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s123
                  rcases Store.boolean_value_term h_a0 with ⟨hx_917, hbv_917⟩ | ⟨hx_917, hbv_917⟩ | ⟨hx_917, hbv_917⟩
                  · ite_branch hbv_917
                    step as ⟨e_v917, he_v917⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v917 (by rw [he_v917]; exact empty_args) hinv123 h64 as ⟨v917, s124, hinv124, h_v917⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 dropping he_v917 e_v917
                    step as ⟨e_v918, he_v918⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v918 (by rw [he_v918]; exact empty_args) hinv124 h64 as ⟨v918, s125, hinv125, h_v918⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 h_v917 dropping he_v918 e_v918
                    step as ⟨e_v919, he_v919⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v919 (by rw [he_v919]; rfl) h_v918 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v919, s126, hinv126, h_v919⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 h_v917 dropping h_v918 he_v919 e_v919 v918
                    step as ⟨e_v920, he_v920⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s126 e_v920 (by rw [he_v920]; rfl) h_v917 h_v919 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v920, s127, hinv127, h_v920⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 dropping h_v917 h_v919 he_v920 e_v920 v917 v919
                    ite_done hinv127 hG with (eo_ite_true_rep _ hx_917 h_v920)
                  · ite_branch hbv_917
                    step as ⟨e_v921, he_v921⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v921 (by rw [he_v921]; exact empty_args) hinv123 h64 as ⟨v921, s124, hinv124, h_v921⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 dropping he_v921 e_v921
                    step as ⟨e_v922, he_v922⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s124 e_v922 (by rw [he_v922]; rfl) h_v921 h_v4 hinv124 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v922, s125, hinv125, h_v922⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 dropping h_v921 he_v922 e_v922 v921
                    ite_done hinv125 hG with (eo_ite_false_rep _ hx_917 h_v922)
                  · ite_branch hbv_917
                    ite_stuck hinv123 hG with hx_917)
                store_step with h_ite_v923 as ⟨v923, s124, hinv124, h_v923⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 dropping h_ite_v923
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s124 0#u32 (0) (by scalar_tac) hinv124 h64 as ⟨v924, s125, hinv125, h_v924⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v916 h_v923 dropping
                step as ⟨e_v925, he_v925⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s125 e_v925 (by rw [he_v925]; rfl) h_v916 h_v923 h_v924 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v925, s126, hinv126, h_v925⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 dropping h_v916 h_v923 h_v924 he_v925 e_v925 v916 v923 v924
                step as ⟨e_v926, he_v926⟩
                store_step with Store.builtin_spec_len s126 e_v926 (by rw [he_v926]; rfl) h_v925 hinv126 h64 as ⟨v926, s127, hinv127, h_v926⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 dropping h_v925 he_v926 e_v926 v925
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s127 2#u32 (-2) (by scalar_tac) hinv127 h64 as ⟨v927, s128, hinv128, h_v927⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 h_v926 dropping
                step as ⟨e_v928, he_v928⟩
                store_step with Store.builtin_spec_add s128 e_v928 (by rw [he_v928]; rfl) h_v926 h_v927 hinv128 h64 as ⟨v928, s129, hinv129, h_v928⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v914 h_v915 dropping h_v926 h_v927 he_v928 e_v928 v926 v927
                step as ⟨e_v929, he_v929⟩
                store_step with Store.builtin_spec_extract s129 e_v929 (by rw [he_v929]; rfl) h_v914 h_v915 h_v928 hinv129 h64 as ⟨v929, s130, hinv130, h_v929⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping h_v914 h_v915 h_v928 he_v929 e_v929 v914 v915 v928
                ite_done hinv130 hG with (eo_ite_true_rep _ hx_905 h_v929)
              · ite_branch hbv_905
                step as ⟨e_v930, he_v930⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v930 (by rw [he_v930]; exact empty_args) hinv117 h64 as ⟨v930, s118, hinv118, h_v930⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping he_v930 e_v930
                have h_ite_v937 := (show if_95_eo__24eo_5fprog_5fconcat_5fcprop s118 a0 v4 ⦃ r s' => s'.Inv ∧ s118.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_95_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s118
                  rcases Store.boolean_value_term h_a0 with ⟨hx_931, hbv_931⟩ | ⟨hx_931, hbv_931⟩ | ⟨hx_931, hbv_931⟩
                  · ite_branch hbv_931
                    step as ⟨e_v931, he_v931⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v931 (by rw [he_v931]; exact empty_args) hinv118 h64 as ⟨v931, s119, hinv119, h_v931⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 dropping he_v931 e_v931
                    step as ⟨e_v932, he_v932⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v932 (by rw [he_v932]; exact empty_args) hinv119 h64 as ⟨v932, s120, hinv120, h_v932⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 h_v931 dropping he_v932 e_v932
                    step as ⟨e_v933, he_v933⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v933 (by rw [he_v933]; rfl) h_v932 h_v4 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v933, s121, hinv121, h_v933⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 h_v931 dropping h_v932 he_v933 e_v933 v932
                    step as ⟨e_v934, he_v934⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v934 (by rw [he_v934]; rfl) h_v931 h_v933 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v934, s122, hinv122, h_v934⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 dropping h_v931 h_v933 he_v934 e_v934 v931 v933
                    ite_done hinv122 hG with (eo_ite_true_rep _ hx_931 h_v934)
                  · ite_branch hbv_931
                    step as ⟨e_v935, he_v935⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v935 (by rw [he_v935]; exact empty_args) hinv118 h64 as ⟨v935, s119, hinv119, h_v935⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 dropping he_v935 e_v935
                    step as ⟨e_v936, he_v936⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v936 (by rw [he_v936]; rfl) h_v935 h_v4 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v936, s120, hinv120, h_v936⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 dropping h_v935 he_v936 e_v936 v935
                    ite_done hinv120 hG with (eo_ite_false_rep _ hx_931 h_v936)
                  · ite_branch hbv_931
                    ite_stuck hinv118 hG with hx_931)
                store_step with h_ite_v937 as ⟨v937, s119, hinv119, h_v937⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 dropping h_ite_v937
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s119 0#u32 (0) (by scalar_tac) hinv119 h64 as ⟨v938, s120, hinv120, h_v938⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v930 h_v937 dropping
                step as ⟨e_v939, he_v939⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s120 e_v939 (by rw [he_v939]; rfl) h_v930 h_v937 h_v938 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v939, s121, hinv121, h_v939⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping h_v930 h_v937 h_v938 he_v939 e_v939 v930 v937 v938
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s121 1#u32 (1) (by scalar_tac) hinv121 h64 as ⟨v940, s122, hinv122, h_v940⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 dropping
                step as ⟨e_v941, he_v941⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s122 e_v941 (by rw [he_v941]; exact empty_args) hinv122 h64 as ⟨v941, s123, hinv123, h_v941⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 dropping he_v941 e_v941
                have h_ite_v948 := (show if_96_eo__24eo_5fprog_5fconcat_5fcprop s123 a0 v4 ⦃ r s' => s'.Inv ∧ s123.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_96_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s123
                  rcases Store.boolean_value_term h_a0 with ⟨hx_942, hbv_942⟩ | ⟨hx_942, hbv_942⟩ | ⟨hx_942, hbv_942⟩
                  · ite_branch hbv_942
                    step as ⟨e_v942, he_v942⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v942 (by rw [he_v942]; exact empty_args) hinv123 h64 as ⟨v942, s124, hinv124, h_v942⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 dropping he_v942 e_v942
                    step as ⟨e_v943, he_v943⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s124 e_v943 (by rw [he_v943]; exact empty_args) hinv124 h64 as ⟨v943, s125, hinv125, h_v943⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 h_v942 dropping he_v943 e_v943
                    step as ⟨e_v944, he_v944⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s125 e_v944 (by rw [he_v944]; rfl) h_v943 h_v4 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v944, s126, hinv126, h_v944⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 h_v942 dropping h_v943 he_v944 e_v944 v943
                    step as ⟨e_v945, he_v945⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s126 e_v945 (by rw [he_v945]; rfl) h_v942 h_v944 hinv126 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v945, s127, hinv127, h_v945⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 dropping h_v942 h_v944 he_v945 e_v945 v942 v944
                    ite_done hinv127 hG with (eo_ite_true_rep _ hx_942 h_v945)
                  · ite_branch hbv_942
                    step as ⟨e_v946, he_v946⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s123 e_v946 (by rw [he_v946]; exact empty_args) hinv123 h64 as ⟨v946, s124, hinv124, h_v946⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 dropping he_v946 e_v946
                    step as ⟨e_v947, he_v947⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s124 e_v947 (by rw [he_v947]; rfl) h_v946 h_v4 hinv124 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v947, s125, hinv125, h_v947⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 dropping h_v946 he_v947 e_v947 v946
                    ite_done hinv125 hG with (eo_ite_false_rep _ hx_942 h_v947)
                  · ite_branch hbv_942
                    ite_stuck hinv123 hG with hx_942)
                store_step with h_ite_v948 as ⟨v948, s124, hinv124, h_v948⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 dropping h_ite_v948
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s124 0#u32 (0) (by scalar_tac) hinv124 h64 as ⟨v949, s125, hinv125, h_v949⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 h_v941 h_v948 dropping
                step as ⟨e_v950, he_v950⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s125 e_v950 (by rw [he_v950]; rfl) h_v941 h_v948 h_v949 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v950, s126, hinv126, h_v950⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 dropping h_v941 h_v948 h_v949 he_v950 e_v950 v941 v948 v949
                step as ⟨e_v951, he_v951⟩
                store_step with Store.builtin_spec_len s126 e_v951 (by rw [he_v951]; rfl) h_v950 hinv126 h64 as ⟨v951, s127, hinv127, h_v951⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 h_v939 h_v940 dropping h_v950 he_v951 e_v951 v950
                step as ⟨e_v952, he_v952⟩
                store_step with Store.builtin_spec_extract s127 e_v952 (by rw [he_v952]; rfl) h_v939 h_v940 h_v951 hinv127 h64 as ⟨v952, s128, hinv128, h_v952⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping h_v939 h_v940 h_v951 he_v952 e_v952 v939 v940 v951
                ite_done hinv128 hG with (eo_ite_false_rep _ hx_905 h_v952)
              · ite_branch hbv_905
                ite_stuck hinv117 hG with hx_905)
            store_step with h_ite_v953 as ⟨v953, s118, hinv118, h_v953⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v904 dropping h_ite_v953
            step as ⟨e_v954, he_v954⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v954 (by rw [he_v954]; rfl) h_v904 h_v953 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v954, s119, hinv119, h_v954⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_v904 h_v953 he_v954 e_v954 v904 v953
            store_step with ih.eo__24str_5fflatten s119 v954 _ hinv119 h64 (hG.rem hrem) h_v954 as ⟨v955, s120, hinv120, h_v955⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_v954 v954
            ite_done hinv120 hG with (eo_ite_false_rep _ hx_850 h_v955)
          · ite_branch hbv_850
            ite_stuck hinv116 hG with hx_850)
        store_step with h_ite_v956 as ⟨v956, s117, hinv117, h_v956⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_ite_v956 hinv116 s116
        have h_ite_v985 := (show if_102_eo__24eo_5fprog_5fconcat_5fcprop s117 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s117.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_102_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s117
          rcases Store.boolean_value_term h_a0 with ⟨hx_957, hbv_957⟩ | ⟨hx_957, hbv_957⟩ | ⟨hx_957, hbv_957⟩
          · ite_branch hbv_957
            step as ⟨e_v957, he_v957⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v957 (by rw [he_v957]; exact empty_args) hinv117 h64 as ⟨v957, s118, hinv118, h_v957⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping he_v957 e_v957
            step as ⟨e_v958, he_v958⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v958 (by rw [he_v958]; exact empty_args) hinv118 h64 as ⟨v958, s119, hinv119, h_v958⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 dropping he_v958 e_v958
            step as ⟨e_v959, he_v959⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v959 (by rw [he_v959]; exact empty_args) hinv119 h64 as ⟨v959, s120, hinv120, h_v959⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 dropping he_v959 e_v959
            have h_ite_v966 := (show if_100_eo__24eo_5fprog_5fconcat_5fcprop s120 a0 v7 ⦃ r s' => s'.Inv ∧ s120.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_100_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s120
              rcases Store.boolean_value_term h_a0 with ⟨hx_960, hbv_960⟩ | ⟨hx_960, hbv_960⟩ | ⟨hx_960, hbv_960⟩
              · ite_branch hbv_960
                step as ⟨e_v960, he_v960⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s120 e_v960 (by rw [he_v960]; exact empty_args) hinv120 h64 as ⟨v960, s121, hinv121, h_v960⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 dropping he_v960 e_v960
                step as ⟨e_v961, he_v961⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s121 e_v961 (by rw [he_v961]; exact empty_args) hinv121 h64 as ⟨v961, s122, hinv122, h_v961⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 h_v960 dropping he_v961 e_v961
                step as ⟨e_v962, he_v962⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s122 e_v962 (by rw [he_v962]; rfl) h_v961 h_v7 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v962, s123, hinv123, h_v962⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 h_v960 dropping h_v961 he_v962 e_v962 v961
                step as ⟨e_v963, he_v963⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s123 e_v963 (by rw [he_v963]; rfl) h_v960 h_v962 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v963, s124, hinv124, h_v963⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 dropping h_v960 h_v962 he_v963 e_v963 v960 v962
                ite_done hinv124 hG with (eo_ite_true_rep _ hx_960 h_v963)
              · ite_branch hbv_960
                step as ⟨e_v964, he_v964⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s120 e_v964 (by rw [he_v964]; exact empty_args) hinv120 h64 as ⟨v964, s121, hinv121, h_v964⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 dropping he_v964 e_v964
                step as ⟨e_v965, he_v965⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v965 (by rw [he_v965]; rfl) h_v964 h_v7 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v965, s122, hinv122, h_v965⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 dropping h_v964 he_v965 e_v965 v964
                ite_done hinv122 hG with (eo_ite_false_rep _ hx_960 h_v965)
              · ite_branch hbv_960
                ite_stuck hinv120 hG with hx_960)
            store_step with h_ite_v966 as ⟨v966, s121, hinv121, h_v966⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 dropping h_ite_v966
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s121 1#u32 (1) (by scalar_tac) hinv121 h64 as ⟨v967, s122, hinv122, h_v967⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 h_v959 h_v966 dropping
            step as ⟨e_v968, he_v968⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s122 e_v968 (by rw [he_v968]; rfl) h_v959 h_v966 h_v967 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v968, s123, hinv123, h_v968⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 h_v958 dropping h_v959 h_v966 h_v967 he_v968 e_v968 v959 v966 v967
            step as ⟨e_v969, he_v969⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s123 e_v969 (by rw [he_v969]; rfl) h_v958 h_v968 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v969, s124, hinv124, h_v969⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 dropping h_v958 h_v968 he_v969 e_v969 v958 v968
            store_step with ih.eo__24str_5fflatten s124 v969 _ hinv124 h64 (hG.rem hrem) h_v969 as ⟨v970, s125, hinv125, h_v970⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v957 dropping h_v969 v969
            step as ⟨e_v971, he_v971⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s125 e_v971 (by rw [he_v971]; rfl) h_v957 h_v970 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v971, s126, hinv126, h_v971⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping h_v957 h_v970 he_v971 e_v971 v957 v970
            ite_done hinv126 hG with (eo_ite_true_rep _ hx_957 h_v971)
          · ite_branch hbv_957
            step as ⟨e_v972, he_v972⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v972 (by rw [he_v972]; exact empty_args) hinv117 h64 as ⟨v972, s118, hinv118, h_v972⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping he_v972 e_v972
            step as ⟨e_v973, he_v973⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v973 (by rw [he_v973]; exact empty_args) hinv118 h64 as ⟨v973, s119, hinv119, h_v973⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 dropping he_v973 e_v973
            have h_ite_v980 := (show if_101_eo__24eo_5fprog_5fconcat_5fcprop s119 a0 v7 ⦃ r s' => s'.Inv ∧ s119.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_101_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s119
              rcases Store.boolean_value_term h_a0 with ⟨hx_974, hbv_974⟩ | ⟨hx_974, hbv_974⟩ | ⟨hx_974, hbv_974⟩
              · ite_branch hbv_974
                step as ⟨e_v974, he_v974⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v974 (by rw [he_v974]; exact empty_args) hinv119 h64 as ⟨v974, s120, hinv120, h_v974⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 dropping he_v974 e_v974
                step as ⟨e_v975, he_v975⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s120 e_v975 (by rw [he_v975]; exact empty_args) hinv120 h64 as ⟨v975, s121, hinv121, h_v975⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 h_v974 dropping he_v975 e_v975
                step as ⟨e_v976, he_v976⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v976 (by rw [he_v976]; rfl) h_v975 h_v7 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v976, s122, hinv122, h_v976⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 h_v974 dropping h_v975 he_v976 e_v976 v975
                step as ⟨e_v977, he_v977⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s122 e_v977 (by rw [he_v977]; rfl) h_v974 h_v976 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v977, s123, hinv123, h_v977⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 dropping h_v974 h_v976 he_v977 e_v977 v974 v976
                ite_done hinv123 hG with (eo_ite_true_rep _ hx_974 h_v977)
              · ite_branch hbv_974
                step as ⟨e_v978, he_v978⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s119 e_v978 (by rw [he_v978]; exact empty_args) hinv119 h64 as ⟨v978, s120, hinv120, h_v978⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 dropping he_v978 e_v978
                step as ⟨e_v979, he_v979⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s120 e_v979 (by rw [he_v979]; rfl) h_v978 h_v7 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v979, s121, hinv121, h_v979⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 dropping h_v978 he_v979 e_v979 v978
                ite_done hinv121 hG with (eo_ite_false_rep _ hx_974 h_v979)
              · ite_branch hbv_974
                ite_stuck hinv119 hG with hx_974)
            store_step with h_ite_v980 as ⟨v980, s120, hinv120, h_v980⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 dropping h_ite_v980
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s120 1#u32 (1) (by scalar_tac) hinv120 h64 as ⟨v981, s121, hinv121, h_v981⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 h_v973 h_v980 dropping
            step as ⟨e_v982, he_v982⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s121 e_v982 (by rw [he_v982]; rfl) h_v973 h_v980 h_v981 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v982, s122, hinv122, h_v982⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 h_v972 dropping h_v973 h_v980 h_v981 he_v982 e_v982 v973 v980 v981
            step as ⟨e_v983, he_v983⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s122 e_v983 (by rw [he_v983]; rfl) h_v972 h_v982 hinv122 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v983, s123, hinv123, h_v983⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping h_v972 h_v982 he_v983 e_v983 v972 v982
            store_step with ih.eo__24str_5fflatten s123 v983 _ hinv123 h64 (hG.rem hrem) h_v983 as ⟨v984, s124, hinv124, h_v984⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping h_v983 v983
            ite_done hinv124 hG with (eo_ite_false_rep _ hx_957 h_v984)
          · ite_branch hbv_957
            ite_stuck hinv117 hG with hx_957)
        store_step with h_ite_v985 as ⟨v985, s118, hinv118, h_v985⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 h_v956 dropping h_ite_v985 hinv117 s117
        store_step with ih.eo__24str_5foverlap_5frec s118 v956 v985 _ _ hinv118 h64 (hG.rem hrem) h_v956 h_v985 as ⟨v986, s119, hinv119, h_v986⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 h_v849 dropping h_v956 h_v985 hinv118 s118 v956 v985
        step as ⟨e_v987, he_v987⟩
        store_step with Store.builtin_spec_add s119 e_v987 (by rw [he_v987]; rfl) h_v849 h_v986 hinv119 h64 as ⟨v987, s120, hinv120, h_v987⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 h_v848 dropping h_v849 h_v986 he_v987 hinv119 e_v987 s119 v849 v986
        store_step with Store.apply_mk_rep s120 v848 v987 _ _ hinv120 h64 h_v848 h_v987 as ⟨v988, s121, hinv121, h_v988⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 h_v681 dropping h_v848 h_v987 hinv120 s120 v848 v987
        store_step with Store.apply_mk_rep s121 v681 v988 _ _ hinv121 h64 h_v681 h_v988 as ⟨v989, s122, hinv122, h_v989⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 h_v680 dropping h_v681 h_v988 hinv121 s121 v681 v988
        store_step with Store.apply_mk_rep s122 v680 v989 _ _ hinv122 h64 h_v680 h_v989 as ⟨v990, s123, hinv123, h_v990⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 h_v676 dropping h_v680 h_v989 hinv122 s122 v680 v989
        store_step with Store.apply_mk_rep s123 v676 v990 _ _ hinv123 h64 h_v676 h_v990 as ⟨v991, s124, hinv124, h_v991⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 h_v672 dropping h_v676 h_v990 hinv123 s123 v676 v990
        store_step with Store.apply_mk_rep s124 v672 v991 _ _ hinv124 h64 h_v672 h_v991 as ⟨v992, s125, hinv125, h_v992⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 dropping h_v672 h_v991 hinv124 s124 v672 v991
        store_step with ih.eo__24eo_5ftypeof s125 v992 _ hinv125 h64 (hG.rem hrem) h_v992 as ⟨v993, s126, hinv126, h_v993⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 h_v671 dropping h_v992 hinv125 s125 v992
        store_step with ih.eo__24eo_5fnil s126 v671 v993 _ _ hinv126 h64 (hG.rem hrem) h_v671 h_v993 as ⟨v994, s127, hinv127, h_v994⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 h_v670 dropping h_v671 h_v993 hinv126 s126 v671 v993
        store_step with Store.apply_mk_rep s127 v670 v994 _ _ hinv127 h64 h_v670 h_v994 as ⟨v995, s128, hinv128, h_v995⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v361 dropping h_v670 h_v994 hinv127 s127 v670 v994
        store_step with Store.apply_mk_rep s128 v361 v995 _ _ hinv128 h64 h_v361 h_v995 as ⟨v996, s129, hinv129, h_v996⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping h_v361 h_v995 hinv128 s128 v361 v995
        ite_done hinv129 hG with (eo_ite_true_rep _ hx_39 h_v996)
      · ite_branch hbv_39
        step as ⟨e_v997, he_v997⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s11 e_v997 (by rw [he_v997]; exact empty_args) hinv11 h64 as ⟨v997, s12, hinv12, h_v997⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping he_v997 e_v997
        step as ⟨e_v998, he_v998⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s12 e_v998 (by rw [he_v998]; exact empty_args) hinv12 h64 as ⟨v998, s13, hinv13, h_v998⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping he_v998 e_v998
        step as ⟨e_v999, he_v999⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s13 e_v999 (by rw [he_v999]; exact empty_args) hinv13 h64 as ⟨v999, s14, hinv14, h_v999⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 dropping he_v999 e_v999
        have h_ite_v1006 := (show if_103_eo__24eo_5fprog_5fconcat_5fcprop s14 a0 v4 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_103_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s14
          rcases Store.boolean_value_term h_a0 with ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩ | ⟨hx_1000, hbv_1000⟩
          · ite_branch hbv_1000
            step as ⟨e_v1000, he_v1000⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s14 e_v1000 (by rw [he_v1000]; exact empty_args) hinv14 h64 as ⟨v1000, s15, hinv15, h_v1000⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping he_v1000 e_v1000
            step as ⟨e_v1001, he_v1001⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s15 e_v1001 (by rw [he_v1001]; exact empty_args) hinv15 h64 as ⟨v1001, s16, hinv16, h_v1001⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1000 dropping he_v1001 e_v1001
            step as ⟨e_v1002, he_v1002⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s16 e_v1002 (by rw [he_v1002]; rfl) h_v1001 h_v4 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1002, s17, hinv17, h_v1002⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1000 dropping h_v1001 he_v1002 e_v1002 v1001
            step as ⟨e_v1003, he_v1003⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s17 e_v1003 (by rw [he_v1003]; rfl) h_v1000 h_v1002 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1003, s18, hinv18, h_v1003⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_v1000 h_v1002 he_v1003 e_v1003 v1000 v1002
            ite_done hinv18 hG with (eo_ite_true_rep _ hx_1000 h_v1003)
          · ite_branch hbv_1000
            step as ⟨e_v1004, he_v1004⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s14 e_v1004 (by rw [he_v1004]; exact empty_args) hinv14 h64 as ⟨v1004, s15, hinv15, h_v1004⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping he_v1004 e_v1004
            step as ⟨e_v1005, he_v1005⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s15 e_v1005 (by rw [he_v1005]; rfl) h_v1004 h_v4 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1005, s16, hinv16, h_v1005⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_v1004 he_v1005 e_v1005 v1004
            ite_done hinv16 hG with (eo_ite_false_rep _ hx_1000 h_v1005)
          · ite_branch hbv_1000
            ite_stuck hinv14 hG with hx_1000)
        store_step with h_ite_v1006 as ⟨v1006, s15, hinv15, h_v1006⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 dropping h_ite_v1006
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v1007, s16, hinv16, h_v1007⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 h_v999 h_v1006 dropping hinv15 s15
        step as ⟨e_v1008, he_v1008⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s16 e_v1008 (by rw [he_v1008]; rfl) h_v999 h_v1006 h_v1007 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1008, s17, hinv17, h_v1008⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v998 dropping h_v1006 h_v1007 h_v999 he_v1008 hinv16 e_v1008 s16 v1006 v1007 v999
        store_step with Store.apply_mk_rep s17 v998 v1008 _ _ hinv17 h64 h_v998 h_v1008 as ⟨v1009, s18, hinv18, h_v1009⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1008 h_v998 hinv17 s17 v1008 v998
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by scalar_tac) hinv18 h64 as ⟨v1010, s19, hinv19, h_v1010⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1009 dropping hinv18 s18
        store_step with Store.apply_mk_rep s19 v1009 v1010 _ _ hinv19 h64 h_v1009 h_v1010 as ⟨v1011, s20, hinv20, h_v1011⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1009 h_v1010 hinv19 s19 v1009 v1010
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s20 1#u32 (1) (by scalar_tac) hinv20 h64 as ⟨v1012, s21, hinv21, h_v1012⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 dropping hinv20 s20
        have h_ite_v1119 := (show if_116_eo__24eo_5fprog_5fconcat_5fcprop s21 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_116_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s21
          rcases Store.boolean_value_term h_a0 with ⟨hx_1013, hbv_1013⟩ | ⟨hx_1013, hbv_1013⟩ | ⟨hx_1013, hbv_1013⟩
          · ite_branch hbv_1013
            step as ⟨e_v1013, he_v1013⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s21 e_v1013 (by rw [he_v1013]; exact empty_args) hinv21 h64 as ⟨v1013, s22, hinv22, h_v1013⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping he_v1013 e_v1013
            step as ⟨e_v1014, he_v1014⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v1014 (by rw [he_v1014]; exact empty_args) hinv22 h64 as ⟨v1014, s23, hinv23, h_v1014⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 dropping he_v1014 e_v1014
            have h_ite_v1063 := (show if_109_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_109_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s23
              rcases Store.boolean_value_term h_a0 with ⟨hx_1015, hbv_1015⟩ | ⟨hx_1015, hbv_1015⟩ | ⟨hx_1015, hbv_1015⟩
              · ite_branch hbv_1015
                step as ⟨e_v1015, he_v1015⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1015 (by rw [he_v1015]; exact empty_args) hinv23 h64 as ⟨v1015, s24, hinv24, h_v1015⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping he_v1015 e_v1015
                have h_ite_v1022 := (show if_104_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_104_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s24
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1016, hbv_1016⟩ | ⟨hx_1016, hbv_1016⟩ | ⟨hx_1016, hbv_1016⟩
                  · ite_branch hbv_1016
                    step as ⟨e_v1016, he_v1016⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1016 (by rw [he_v1016]; exact empty_args) hinv24 h64 as ⟨v1016, s25, hinv25, h_v1016⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 dropping he_v1016 e_v1016
                    step as ⟨e_v1017, he_v1017⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v1017 (by rw [he_v1017]; exact empty_args) hinv25 h64 as ⟨v1017, s26, hinv26, h_v1017⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 h_v1016 dropping he_v1017 e_v1017
                    step as ⟨e_v1018, he_v1018⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1018 (by rw [he_v1018]; rfl) h_v1017 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1018, s27, hinv27, h_v1018⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 h_v1016 dropping h_v1017 he_v1018 e_v1018 v1017
                    step as ⟨e_v1019, he_v1019⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1019 (by rw [he_v1019]; rfl) h_v1016 h_v1018 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1019, s28, hinv28, h_v1019⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 dropping h_v1016 h_v1018 he_v1019 e_v1019 v1016 v1018
                    ite_done hinv28 hG with (eo_ite_true_rep _ hx_1016 h_v1019)
                  · ite_branch hbv_1016
                    step as ⟨e_v1020, he_v1020⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1020 (by rw [he_v1020]; exact empty_args) hinv24 h64 as ⟨v1020, s25, hinv25, h_v1020⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 dropping he_v1020 e_v1020
                    step as ⟨e_v1021, he_v1021⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1021 (by rw [he_v1021]; rfl) h_v1020 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1021, s26, hinv26, h_v1021⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 dropping h_v1020 he_v1021 e_v1021 v1020
                    ite_done hinv26 hG with (eo_ite_false_rep _ hx_1016 h_v1021)
                  · ite_branch hbv_1016
                    ite_stuck hinv24 hG with hx_1016)
                store_step with h_ite_v1022 as ⟨v1022, s25, hinv25, h_v1022⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 dropping h_ite_v1022
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v1023, s26, hinv26, h_v1023⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1015 h_v1022 dropping
                step as ⟨e_v1024, he_v1024⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1024 (by rw [he_v1024]; rfl) h_v1015 h_v1022 h_v1023 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1024, s27, hinv27, h_v1024⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping h_v1015 h_v1022 h_v1023 he_v1024 e_v1024 v1015 v1022 v1023
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by scalar_tac) hinv27 h64 as ⟨v1025, s28, hinv28, h_v1025⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 dropping
                step as ⟨e_v1026, he_v1026⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1026 (by rw [he_v1026]; exact empty_args) hinv28 h64 as ⟨v1026, s29, hinv29, h_v1026⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 dropping he_v1026 e_v1026
                have h_ite_v1033 := (show if_105_eo__24eo_5fprog_5fconcat_5fcprop s29 a0 v4 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_105_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s29
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1027, hbv_1027⟩ | ⟨hx_1027, hbv_1027⟩ | ⟨hx_1027, hbv_1027⟩
                  · ite_branch hbv_1027
                    step as ⟨e_v1027, he_v1027⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1027 (by rw [he_v1027]; exact empty_args) hinv29 h64 as ⟨v1027, s30, hinv30, h_v1027⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping he_v1027 e_v1027
                    step as ⟨e_v1028, he_v1028⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s30 e_v1028 (by rw [he_v1028]; exact empty_args) hinv30 h64 as ⟨v1028, s31, hinv31, h_v1028⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1027 dropping he_v1028 e_v1028
                    step as ⟨e_v1029, he_v1029⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s31 e_v1029 (by rw [he_v1029]; rfl) h_v1028 h_v4 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1029, s32, hinv32, h_v1029⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1027 dropping h_v1028 he_v1029 e_v1029 v1028
                    step as ⟨e_v1030, he_v1030⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s32 e_v1030 (by rw [he_v1030]; rfl) h_v1027 h_v1029 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1030, s33, hinv33, h_v1030⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_v1027 h_v1029 he_v1030 e_v1030 v1027 v1029
                    ite_done hinv33 hG with (eo_ite_true_rep _ hx_1027 h_v1030)
                  · ite_branch hbv_1027
                    step as ⟨e_v1031, he_v1031⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1031 (by rw [he_v1031]; exact empty_args) hinv29 h64 as ⟨v1031, s30, hinv30, h_v1031⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping he_v1031 e_v1031
                    step as ⟨e_v1032, he_v1032⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1032 (by rw [he_v1032]; rfl) h_v1031 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1032, s31, hinv31, h_v1032⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_v1031 he_v1032 e_v1032 v1031
                    ite_done hinv31 hG with (eo_ite_false_rep _ hx_1027 h_v1032)
                  · ite_branch hbv_1027
                    ite_stuck hinv29 hG with hx_1027)
                store_step with h_ite_v1033 as ⟨v1033, s30, hinv30, h_v1033⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 dropping h_ite_v1033
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by scalar_tac) hinv30 h64 as ⟨v1034, s31, hinv31, h_v1034⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1026 h_v1033 dropping
                step as ⟨e_v1035, he_v1035⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1035 (by rw [he_v1035]; rfl) h_v1026 h_v1033 h_v1034 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1035, s32, hinv32, h_v1035⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1026 h_v1033 h_v1034 he_v1035 e_v1035 v1026 v1033 v1034
                step as ⟨e_v1036, he_v1036⟩
                store_step with Store.builtin_spec_len s32 e_v1036 (by rw [he_v1036]; rfl) h_v1035 hinv32 h64 as ⟨v1036, s33, hinv33, h_v1036⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1035 he_v1036 e_v1036 v1035
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s33 2#u32 (-2) (by scalar_tac) hinv33 h64 as ⟨v1037, s34, hinv34, h_v1037⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 h_v1036 dropping
                step as ⟨e_v1038, he_v1038⟩
                store_step with Store.builtin_spec_add s34 e_v1038 (by rw [he_v1038]; rfl) h_v1036 h_v1037 hinv34 h64 as ⟨v1038, s35, hinv35, h_v1038⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1024 h_v1025 dropping h_v1036 h_v1037 he_v1038 e_v1038 v1036 v1037
                step as ⟨e_v1039, he_v1039⟩
                store_step with Store.builtin_spec_extract s35 e_v1039 (by rw [he_v1039]; rfl) h_v1024 h_v1025 h_v1038 hinv35 h64 as ⟨v1039, s36, hinv36, h_v1039⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping h_v1024 h_v1025 h_v1038 he_v1039 e_v1039 v1024 v1025 v1038
                ite_done hinv36 hG with (eo_ite_true_rep _ hx_1015 h_v1039)
              · ite_branch hbv_1015
                step as ⟨e_v1040, he_v1040⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1040 (by rw [he_v1040]; exact empty_args) hinv23 h64 as ⟨v1040, s24, hinv24, h_v1040⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping he_v1040 e_v1040
                have h_ite_v1047 := (show if_106_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v4 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_106_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s24
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1041, hbv_1041⟩ | ⟨hx_1041, hbv_1041⟩ | ⟨hx_1041, hbv_1041⟩
                  · ite_branch hbv_1041
                    step as ⟨e_v1041, he_v1041⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1041 (by rw [he_v1041]; exact empty_args) hinv24 h64 as ⟨v1041, s25, hinv25, h_v1041⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 dropping he_v1041 e_v1041
                    step as ⟨e_v1042, he_v1042⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v1042 (by rw [he_v1042]; exact empty_args) hinv25 h64 as ⟨v1042, s26, hinv26, h_v1042⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 h_v1041 dropping he_v1042 e_v1042
                    step as ⟨e_v1043, he_v1043⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1043 (by rw [he_v1043]; rfl) h_v1042 h_v4 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1043, s27, hinv27, h_v1043⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 h_v1041 dropping h_v1042 he_v1043 e_v1043 v1042
                    step as ⟨e_v1044, he_v1044⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1044 (by rw [he_v1044]; rfl) h_v1041 h_v1043 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1044, s28, hinv28, h_v1044⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 dropping h_v1041 h_v1043 he_v1044 e_v1044 v1041 v1043
                    ite_done hinv28 hG with (eo_ite_true_rep _ hx_1041 h_v1044)
                  · ite_branch hbv_1041
                    step as ⟨e_v1045, he_v1045⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1045 (by rw [he_v1045]; exact empty_args) hinv24 h64 as ⟨v1045, s25, hinv25, h_v1045⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 dropping he_v1045 e_v1045
                    step as ⟨e_v1046, he_v1046⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1046 (by rw [he_v1046]; rfl) h_v1045 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1046, s26, hinv26, h_v1046⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 dropping h_v1045 he_v1046 e_v1046 v1045
                    ite_done hinv26 hG with (eo_ite_false_rep _ hx_1041 h_v1046)
                  · ite_branch hbv_1041
                    ite_stuck hinv24 hG with hx_1041)
                store_step with h_ite_v1047 as ⟨v1047, s25, hinv25, h_v1047⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 dropping h_ite_v1047
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s25 0#u32 (0) (by scalar_tac) hinv25 h64 as ⟨v1048, s26, hinv26, h_v1048⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1040 h_v1047 dropping
                step as ⟨e_v1049, he_v1049⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1049 (by rw [he_v1049]; rfl) h_v1040 h_v1047 h_v1048 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1049, s27, hinv27, h_v1049⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping h_v1040 h_v1047 h_v1048 he_v1049 e_v1049 v1040 v1047 v1048
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by scalar_tac) hinv27 h64 as ⟨v1050, s28, hinv28, h_v1050⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 dropping
                step as ⟨e_v1051, he_v1051⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1051 (by rw [he_v1051]; exact empty_args) hinv28 h64 as ⟨v1051, s29, hinv29, h_v1051⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 dropping he_v1051 e_v1051
                have h_ite_v1058 := (show if_107_eo__24eo_5fprog_5fconcat_5fcprop s29 a0 v4 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_107_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s29
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1052, hbv_1052⟩ | ⟨hx_1052, hbv_1052⟩ | ⟨hx_1052, hbv_1052⟩
                  · ite_branch hbv_1052
                    step as ⟨e_v1052, he_v1052⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1052 (by rw [he_v1052]; exact empty_args) hinv29 h64 as ⟨v1052, s30, hinv30, h_v1052⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping he_v1052 e_v1052
                    step as ⟨e_v1053, he_v1053⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s30 e_v1053 (by rw [he_v1053]; exact empty_args) hinv30 h64 as ⟨v1053, s31, hinv31, h_v1053⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1052 dropping he_v1053 e_v1053
                    step as ⟨e_v1054, he_v1054⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s31 e_v1054 (by rw [he_v1054]; rfl) h_v1053 h_v4 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1054, s32, hinv32, h_v1054⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1052 dropping h_v1053 he_v1054 e_v1054 v1053
                    step as ⟨e_v1055, he_v1055⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s32 e_v1055 (by rw [he_v1055]; rfl) h_v1052 h_v1054 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1055, s33, hinv33, h_v1055⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_v1052 h_v1054 he_v1055 e_v1055 v1052 v1054
                    ite_done hinv33 hG with (eo_ite_true_rep _ hx_1052 h_v1055)
                  · ite_branch hbv_1052
                    step as ⟨e_v1056, he_v1056⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1056 (by rw [he_v1056]; exact empty_args) hinv29 h64 as ⟨v1056, s30, hinv30, h_v1056⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping he_v1056 e_v1056
                    step as ⟨e_v1057, he_v1057⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1057 (by rw [he_v1057]; rfl) h_v1056 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1057, s31, hinv31, h_v1057⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_v1056 he_v1057 e_v1057 v1056
                    ite_done hinv31 hG with (eo_ite_false_rep _ hx_1052 h_v1057)
                  · ite_branch hbv_1052
                    ite_stuck hinv29 hG with hx_1052)
                store_step with h_ite_v1058 as ⟨v1058, s30, hinv30, h_v1058⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 dropping h_ite_v1058
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by scalar_tac) hinv30 h64 as ⟨v1059, s31, hinv31, h_v1059⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 h_v1051 h_v1058 dropping
                step as ⟨e_v1060, he_v1060⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1060 (by rw [he_v1060]; rfl) h_v1051 h_v1058 h_v1059 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1060, s32, hinv32, h_v1060⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 dropping h_v1051 h_v1058 h_v1059 he_v1060 e_v1060 v1051 v1058 v1059
                step as ⟨e_v1061, he_v1061⟩
                store_step with Store.builtin_spec_len s32 e_v1061 (by rw [he_v1061]; rfl) h_v1060 hinv32 h64 as ⟨v1061, s33, hinv33, h_v1061⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 h_v1049 h_v1050 dropping h_v1060 he_v1061 e_v1061 v1060
                step as ⟨e_v1062, he_v1062⟩
                store_step with Store.builtin_spec_extract s33 e_v1062 (by rw [he_v1062]; rfl) h_v1049 h_v1050 h_v1061 hinv33 h64 as ⟨v1062, s34, hinv34, h_v1062⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping h_v1049 h_v1050 h_v1061 he_v1062 e_v1062 v1049 v1050 v1061
                ite_done hinv34 hG with (eo_ite_false_rep _ hx_1015 h_v1062)
              · ite_branch hbv_1015
                ite_stuck hinv23 hG with hx_1015)
            store_step with h_ite_v1063 as ⟨v1063, s24, hinv24, h_v1063⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 h_v1014 dropping h_ite_v1063
            step as ⟨e_v1064, he_v1064⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1064 (by rw [he_v1064]; rfl) h_v1014 h_v1063 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1064, s25, hinv25, h_v1064⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 dropping h_v1014 h_v1063 he_v1064 e_v1064 v1014 v1063
            store_step with ih.eo__24str_5fflatten s25 v1064 _ hinv25 h64 (hG.rem hrem) h_v1064 as ⟨v1065, s26, hinv26, h_v1065⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1013 dropping h_v1064 v1064
            step as ⟨e_v1066, he_v1066⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1066 (by rw [he_v1066]; rfl) h_v1013 h_v1065 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1066, s27, hinv27, h_v1066⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_v1013 h_v1065 he_v1066 e_v1066 v1013 v1065
            ite_done hinv27 hG with (eo_ite_true_rep _ hx_1013 h_v1066)
          · ite_branch hbv_1013
            step as ⟨e_v1067, he_v1067⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s21 e_v1067 (by rw [he_v1067]; exact empty_args) hinv21 h64 as ⟨v1067, s22, hinv22, h_v1067⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping he_v1067 e_v1067
            have h_ite_v1116 := (show if_115_eo__24eo_5fprog_5fconcat_5fcprop s22 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_115_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s22
              rcases Store.boolean_value_term h_a0 with ⟨hx_1068, hbv_1068⟩ | ⟨hx_1068, hbv_1068⟩ | ⟨hx_1068, hbv_1068⟩
              · ite_branch hbv_1068
                step as ⟨e_v1068, he_v1068⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v1068 (by rw [he_v1068]; exact empty_args) hinv22 h64 as ⟨v1068, s23, hinv23, h_v1068⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping he_v1068 e_v1068
                have h_ite_v1075 := (show if_110_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_110_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s23
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1069, hbv_1069⟩ | ⟨hx_1069, hbv_1069⟩ | ⟨hx_1069, hbv_1069⟩
                  · ite_branch hbv_1069
                    step as ⟨e_v1069, he_v1069⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1069 (by rw [he_v1069]; exact empty_args) hinv23 h64 as ⟨v1069, s24, hinv24, h_v1069⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 dropping he_v1069 e_v1069
                    step as ⟨e_v1070, he_v1070⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1070 (by rw [he_v1070]; exact empty_args) hinv24 h64 as ⟨v1070, s25, hinv25, h_v1070⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 h_v1069 dropping he_v1070 e_v1070
                    step as ⟨e_v1071, he_v1071⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1071 (by rw [he_v1071]; rfl) h_v1070 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1071, s26, hinv26, h_v1071⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 h_v1069 dropping h_v1070 he_v1071 e_v1071 v1070
                    step as ⟨e_v1072, he_v1072⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1072 (by rw [he_v1072]; rfl) h_v1069 h_v1071 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1072, s27, hinv27, h_v1072⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 dropping h_v1069 h_v1071 he_v1072 e_v1072 v1069 v1071
                    ite_done hinv27 hG with (eo_ite_true_rep _ hx_1069 h_v1072)
                  · ite_branch hbv_1069
                    step as ⟨e_v1073, he_v1073⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1073 (by rw [he_v1073]; exact empty_args) hinv23 h64 as ⟨v1073, s24, hinv24, h_v1073⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 dropping he_v1073 e_v1073
                    step as ⟨e_v1074, he_v1074⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1074 (by rw [he_v1074]; rfl) h_v1073 h_v4 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1074, s25, hinv25, h_v1074⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 dropping h_v1073 he_v1074 e_v1074 v1073
                    ite_done hinv25 hG with (eo_ite_false_rep _ hx_1069 h_v1074)
                  · ite_branch hbv_1069
                    ite_stuck hinv23 hG with hx_1069)
                store_step with h_ite_v1075 as ⟨v1075, s24, hinv24, h_v1075⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 dropping h_ite_v1075
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v1076, s25, hinv25, h_v1076⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1068 h_v1075 dropping
                step as ⟨e_v1077, he_v1077⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1077 (by rw [he_v1077]; rfl) h_v1068 h_v1075 h_v1076 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1077, s26, hinv26, h_v1077⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping h_v1068 h_v1075 h_v1076 he_v1077 e_v1077 v1068 v1075 v1076
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by scalar_tac) hinv26 h64 as ⟨v1078, s27, hinv27, h_v1078⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 dropping
                step as ⟨e_v1079, he_v1079⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s27 e_v1079 (by rw [he_v1079]; exact empty_args) hinv27 h64 as ⟨v1079, s28, hinv28, h_v1079⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 dropping he_v1079 e_v1079
                have h_ite_v1086 := (show if_111_eo__24eo_5fprog_5fconcat_5fcprop s28 a0 v4 ⦃ r s' => s'.Inv ∧ s28.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_111_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s28
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1080, hbv_1080⟩ | ⟨hx_1080, hbv_1080⟩ | ⟨hx_1080, hbv_1080⟩
                  · ite_branch hbv_1080
                    step as ⟨e_v1080, he_v1080⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1080 (by rw [he_v1080]; exact empty_args) hinv28 h64 as ⟨v1080, s29, hinv29, h_v1080⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 dropping he_v1080 e_v1080
                    step as ⟨e_v1081, he_v1081⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1081 (by rw [he_v1081]; exact empty_args) hinv29 h64 as ⟨v1081, s30, hinv30, h_v1081⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 h_v1080 dropping he_v1081 e_v1081
                    step as ⟨e_v1082, he_v1082⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1082 (by rw [he_v1082]; rfl) h_v1081 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1082, s31, hinv31, h_v1082⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 h_v1080 dropping h_v1081 he_v1082 e_v1082 v1081
                    step as ⟨e_v1083, he_v1083⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1083 (by rw [he_v1083]; rfl) h_v1080 h_v1082 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1083, s32, hinv32, h_v1083⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_v1080 h_v1082 he_v1083 e_v1083 v1080 v1082
                    ite_done hinv32 hG with (eo_ite_true_rep _ hx_1080 h_v1083)
                  · ite_branch hbv_1080
                    step as ⟨e_v1084, he_v1084⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1084 (by rw [he_v1084]; exact empty_args) hinv28 h64 as ⟨v1084, s29, hinv29, h_v1084⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 dropping he_v1084 e_v1084
                    step as ⟨e_v1085, he_v1085⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s29 e_v1085 (by rw [he_v1085]; rfl) h_v1084 h_v4 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1085, s30, hinv30, h_v1085⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_v1084 he_v1085 e_v1085 v1084
                    ite_done hinv30 hG with (eo_ite_false_rep _ hx_1080 h_v1085)
                  · ite_branch hbv_1080
                    ite_stuck hinv28 hG with hx_1080)
                store_step with h_ite_v1086 as ⟨v1086, s29, hinv29, h_v1086⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 dropping h_ite_v1086
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v1087, s30, hinv30, h_v1087⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1079 h_v1086 dropping
                step as ⟨e_v1088, he_v1088⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1088 (by rw [he_v1088]; rfl) h_v1079 h_v1086 h_v1087 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1088, s31, hinv31, h_v1088⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 dropping h_v1079 h_v1086 h_v1087 he_v1088 e_v1088 v1079 v1086 v1087
                step as ⟨e_v1089, he_v1089⟩
                store_step with Store.builtin_spec_len s31 e_v1089 (by rw [he_v1089]; rfl) h_v1088 hinv31 h64 as ⟨v1089, s32, hinv32, h_v1089⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 dropping h_v1088 he_v1089 e_v1089 v1088
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s32 2#u32 (-2) (by scalar_tac) hinv32 h64 as ⟨v1090, s33, hinv33, h_v1090⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 h_v1089 dropping
                step as ⟨e_v1091, he_v1091⟩
                store_step with Store.builtin_spec_add s33 e_v1091 (by rw [he_v1091]; rfl) h_v1089 h_v1090 hinv33 h64 as ⟨v1091, s34, hinv34, h_v1091⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1077 h_v1078 dropping h_v1089 h_v1090 he_v1091 e_v1091 v1089 v1090
                step as ⟨e_v1092, he_v1092⟩
                store_step with Store.builtin_spec_extract s34 e_v1092 (by rw [he_v1092]; rfl) h_v1077 h_v1078 h_v1091 hinv34 h64 as ⟨v1092, s35, hinv35, h_v1092⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping h_v1077 h_v1078 h_v1091 he_v1092 e_v1092 v1077 v1078 v1091
                ite_done hinv35 hG with (eo_ite_true_rep _ hx_1068 h_v1092)
              · ite_branch hbv_1068
                step as ⟨e_v1093, he_v1093⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v1093 (by rw [he_v1093]; exact empty_args) hinv22 h64 as ⟨v1093, s23, hinv23, h_v1093⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping he_v1093 e_v1093
                have h_ite_v1100 := (show if_112_eo__24eo_5fprog_5fconcat_5fcprop s23 a0 v4 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_112_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s23
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1094, hbv_1094⟩ | ⟨hx_1094, hbv_1094⟩ | ⟨hx_1094, hbv_1094⟩
                  · ite_branch hbv_1094
                    step as ⟨e_v1094, he_v1094⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1094 (by rw [he_v1094]; exact empty_args) hinv23 h64 as ⟨v1094, s24, hinv24, h_v1094⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 dropping he_v1094 e_v1094
                    step as ⟨e_v1095, he_v1095⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1095 (by rw [he_v1095]; exact empty_args) hinv24 h64 as ⟨v1095, s25, hinv25, h_v1095⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 h_v1094 dropping he_v1095 e_v1095
                    step as ⟨e_v1096, he_v1096⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1096 (by rw [he_v1096]; rfl) h_v1095 h_v4 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1096, s26, hinv26, h_v1096⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 h_v1094 dropping h_v1095 he_v1096 e_v1096 v1095
                    step as ⟨e_v1097, he_v1097⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1097 (by rw [he_v1097]; rfl) h_v1094 h_v1096 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1097, s27, hinv27, h_v1097⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 dropping h_v1094 h_v1096 he_v1097 e_v1097 v1094 v1096
                    ite_done hinv27 hG with (eo_ite_true_rep _ hx_1094 h_v1097)
                  · ite_branch hbv_1094
                    step as ⟨e_v1098, he_v1098⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1098 (by rw [he_v1098]; exact empty_args) hinv23 h64 as ⟨v1098, s24, hinv24, h_v1098⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 dropping he_v1098 e_v1098
                    step as ⟨e_v1099, he_v1099⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v1099 (by rw [he_v1099]; rfl) h_v1098 h_v4 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1099, s25, hinv25, h_v1099⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 dropping h_v1098 he_v1099 e_v1099 v1098
                    ite_done hinv25 hG with (eo_ite_false_rep _ hx_1094 h_v1099)
                  · ite_branch hbv_1094
                    ite_stuck hinv23 hG with hx_1094)
                store_step with h_ite_v1100 as ⟨v1100, s24, hinv24, h_v1100⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 dropping h_ite_v1100
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by scalar_tac) hinv24 h64 as ⟨v1101, s25, hinv25, h_v1101⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1093 h_v1100 dropping
                step as ⟨e_v1102, he_v1102⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s25 e_v1102 (by rw [he_v1102]; rfl) h_v1093 h_v1100 h_v1101 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1102, s26, hinv26, h_v1102⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping h_v1093 h_v1100 h_v1101 he_v1102 e_v1102 v1093 v1100 v1101
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by scalar_tac) hinv26 h64 as ⟨v1103, s27, hinv27, h_v1103⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 dropping
                step as ⟨e_v1104, he_v1104⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s27 e_v1104 (by rw [he_v1104]; exact empty_args) hinv27 h64 as ⟨v1104, s28, hinv28, h_v1104⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 dropping he_v1104 e_v1104
                have h_ite_v1111 := (show if_113_eo__24eo_5fprog_5fconcat_5fcprop s28 a0 v4 ⦃ r s' => s'.Inv ∧ s28.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_113_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s28
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1105, hbv_1105⟩ | ⟨hx_1105, hbv_1105⟩ | ⟨hx_1105, hbv_1105⟩
                  · ite_branch hbv_1105
                    step as ⟨e_v1105, he_v1105⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1105 (by rw [he_v1105]; exact empty_args) hinv28 h64 as ⟨v1105, s29, hinv29, h_v1105⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 dropping he_v1105 e_v1105
                    step as ⟨e_v1106, he_v1106⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s29 e_v1106 (by rw [he_v1106]; exact empty_args) hinv29 h64 as ⟨v1106, s30, hinv30, h_v1106⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 h_v1105 dropping he_v1106 e_v1106
                    step as ⟨e_v1107, he_v1107⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s30 e_v1107 (by rw [he_v1107]; rfl) h_v1106 h_v4 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1107, s31, hinv31, h_v1107⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 h_v1105 dropping h_v1106 he_v1107 e_v1107 v1106
                    step as ⟨e_v1108, he_v1108⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s31 e_v1108 (by rw [he_v1108]; rfl) h_v1105 h_v1107 hinv31 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1108, s32, hinv32, h_v1108⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_v1105 h_v1107 he_v1108 e_v1108 v1105 v1107
                    ite_done hinv32 hG with (eo_ite_true_rep _ hx_1105 h_v1108)
                  · ite_branch hbv_1105
                    step as ⟨e_v1109, he_v1109⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s28 e_v1109 (by rw [he_v1109]; exact empty_args) hinv28 h64 as ⟨v1109, s29, hinv29, h_v1109⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 dropping he_v1109 e_v1109
                    step as ⟨e_v1110, he_v1110⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s29 e_v1110 (by rw [he_v1110]; rfl) h_v1109 h_v4 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1110, s30, hinv30, h_v1110⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_v1109 he_v1110 e_v1110 v1109
                    ite_done hinv30 hG with (eo_ite_false_rep _ hx_1105 h_v1110)
                  · ite_branch hbv_1105
                    ite_stuck hinv28 hG with hx_1105)
                store_step with h_ite_v1111 as ⟨v1111, s29, hinv29, h_v1111⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 dropping h_ite_v1111
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by scalar_tac) hinv29 h64 as ⟨v1112, s30, hinv30, h_v1112⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 h_v1104 h_v1111 dropping
                step as ⟨e_v1113, he_v1113⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1113 (by rw [he_v1113]; rfl) h_v1104 h_v1111 h_v1112 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1113, s31, hinv31, h_v1113⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 dropping h_v1104 h_v1111 h_v1112 he_v1113 e_v1113 v1104 v1111 v1112
                step as ⟨e_v1114, he_v1114⟩
                store_step with Store.builtin_spec_len s31 e_v1114 (by rw [he_v1114]; rfl) h_v1113 hinv31 h64 as ⟨v1114, s32, hinv32, h_v1114⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 h_v1102 h_v1103 dropping h_v1113 he_v1114 e_v1114 v1113
                step as ⟨e_v1115, he_v1115⟩
                store_step with Store.builtin_spec_extract s32 e_v1115 (by rw [he_v1115]; rfl) h_v1102 h_v1103 h_v1114 hinv32 h64 as ⟨v1115, s33, hinv33, h_v1115⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping h_v1102 h_v1103 h_v1114 he_v1115 e_v1115 v1102 v1103 v1114
                ite_done hinv33 hG with (eo_ite_false_rep _ hx_1068 h_v1115)
              · ite_branch hbv_1068
                ite_stuck hinv22 hG with hx_1068)
            store_step with h_ite_v1116 as ⟨v1116, s23, hinv23, h_v1116⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1067 dropping h_ite_v1116
            step as ⟨e_v1117, he_v1117⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v1117 (by rw [he_v1117]; rfl) h_v1067 h_v1116 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1117, s24, hinv24, h_v1117⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_v1067 h_v1116 he_v1117 e_v1117 v1067 v1116
            store_step with ih.eo__24str_5fflatten s24 v1117 _ hinv24 h64 (hG.rem hrem) h_v1117 as ⟨v1118, s25, hinv25, h_v1118⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_v1117 v1117
            ite_done hinv25 hG with (eo_ite_false_rep _ hx_1013 h_v1118)
          · ite_branch hbv_1013
            ite_stuck hinv21 hG with hx_1013)
        store_step with h_ite_v1119 as ⟨v1119, s22, hinv22, h_v1119⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_ite_v1119 hinv21 s21
        have h_ite_v1148 := (show if_119_eo__24eo_5fprog_5fconcat_5fcprop s22 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s22.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_119_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s22
          rcases Store.boolean_value_term h_a0 with ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩ | ⟨hx_1120, hbv_1120⟩
          · ite_branch hbv_1120
            step as ⟨e_v1120, he_v1120⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v1120 (by rw [he_v1120]; exact empty_args) hinv22 h64 as ⟨v1120, s23, hinv23, h_v1120⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping he_v1120 e_v1120
            step as ⟨e_v1121, he_v1121⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1121 (by rw [he_v1121]; exact empty_args) hinv23 h64 as ⟨v1121, s24, hinv24, h_v1121⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping he_v1121 e_v1121
            step as ⟨e_v1122, he_v1122⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1122 (by rw [he_v1122]; exact empty_args) hinv24 h64 as ⟨v1122, s25, hinv25, h_v1122⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 dropping he_v1122 e_v1122
            have h_ite_v1129 := (show if_117_eo__24eo_5fprog_5fconcat_5fcprop s25 a0 v7 ⦃ r s' => s'.Inv ∧ s25.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_117_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s25
              rcases Store.boolean_value_term h_a0 with ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩ | ⟨hx_1123, hbv_1123⟩
              · ite_branch hbv_1123
                step as ⟨e_v1123, he_v1123⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v1123 (by rw [he_v1123]; exact empty_args) hinv25 h64 as ⟨v1123, s26, hinv26, h_v1123⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping he_v1123 e_v1123
                step as ⟨e_v1124, he_v1124⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s26 e_v1124 (by rw [he_v1124]; exact empty_args) hinv26 h64 as ⟨v1124, s27, hinv27, h_v1124⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1123 dropping he_v1124 e_v1124
                step as ⟨e_v1125, he_v1125⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1125 (by rw [he_v1125]; rfl) h_v1124 h_v7 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1125, s28, hinv28, h_v1125⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1123 dropping h_v1124 he_v1125 e_v1125 v1124
                step as ⟨e_v1126, he_v1126⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s28 e_v1126 (by rw [he_v1126]; rfl) h_v1123 h_v1125 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1126, s29, hinv29, h_v1126⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_v1123 h_v1125 he_v1126 e_v1126 v1123 v1125
                ite_done hinv29 hG with (eo_ite_true_rep _ hx_1123 h_v1126)
              · ite_branch hbv_1123
                step as ⟨e_v1127, he_v1127⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v1127 (by rw [he_v1127]; exact empty_args) hinv25 h64 as ⟨v1127, s26, hinv26, h_v1127⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping he_v1127 e_v1127
                step as ⟨e_v1128, he_v1128⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1128 (by rw [he_v1128]; rfl) h_v1127 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1128, s27, hinv27, h_v1128⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_v1127 he_v1128 e_v1128 v1127
                ite_done hinv27 hG with (eo_ite_false_rep _ hx_1123 h_v1128)
              · ite_branch hbv_1123
                ite_stuck hinv25 hG with hx_1123)
            store_step with h_ite_v1129 as ⟨v1129, s26, hinv26, h_v1129⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 dropping h_ite_v1129
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s26 1#u32 (1) (by scalar_tac) hinv26 h64 as ⟨v1130, s27, hinv27, h_v1130⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 h_v1122 h_v1129 dropping
            step as ⟨e_v1131, he_v1131⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1131 (by rw [he_v1131]; rfl) h_v1122 h_v1129 h_v1130 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1131, s28, hinv28, h_v1131⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 h_v1121 dropping h_v1122 h_v1129 h_v1130 he_v1131 e_v1131 v1122 v1129 v1130
            step as ⟨e_v1132, he_v1132⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s28 e_v1132 (by rw [he_v1132]; rfl) h_v1121 h_v1131 hinv28 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1132, s29, hinv29, h_v1132⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping h_v1121 h_v1131 he_v1132 e_v1132 v1121 v1131
            store_step with ih.eo__24str_5fflatten s29 v1132 _ hinv29 h64 (hG.rem hrem) h_v1132 as ⟨v1133, s30, hinv30, h_v1133⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1120 dropping h_v1132 v1132
            step as ⟨e_v1134, he_v1134⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s30 e_v1134 (by rw [he_v1134]; rfl) h_v1120 h_v1133 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1134, s31, hinv31, h_v1134⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1120 h_v1133 he_v1134 e_v1134 v1120 v1133
            ite_done hinv31 hG with (eo_ite_true_rep _ hx_1120 h_v1134)
          · ite_branch hbv_1120
            step as ⟨e_v1135, he_v1135⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v1135 (by rw [he_v1135]; exact empty_args) hinv22 h64 as ⟨v1135, s23, hinv23, h_v1135⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping he_v1135 e_v1135
            step as ⟨e_v1136, he_v1136⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v1136 (by rw [he_v1136]; exact empty_args) hinv23 h64 as ⟨v1136, s24, hinv24, h_v1136⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 dropping he_v1136 e_v1136
            have h_ite_v1143 := (show if_118_eo__24eo_5fprog_5fconcat_5fcprop s24 a0 v7 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_118_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s24
              rcases Store.boolean_value_term h_a0 with ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩
              · ite_branch hbv_1137
                step as ⟨e_v1137, he_v1137⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1137 (by rw [he_v1137]; exact empty_args) hinv24 h64 as ⟨v1137, s25, hinv25, h_v1137⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping he_v1137 e_v1137
                step as ⟨e_v1138, he_v1138⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s25 e_v1138 (by rw [he_v1138]; exact empty_args) hinv25 h64 as ⟨v1138, s26, hinv26, h_v1138⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1137 dropping he_v1138 e_v1138
                step as ⟨e_v1139, he_v1139⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s26 e_v1139 (by rw [he_v1139]; rfl) h_v1138 h_v7 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1139, s27, hinv27, h_v1139⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1137 dropping h_v1138 he_v1139 e_v1139 v1138
                step as ⟨e_v1140, he_v1140⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v1140 (by rw [he_v1140]; rfl) h_v1137 h_v1139 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1140, s28, hinv28, h_v1140⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_v1137 h_v1139 he_v1140 e_v1140 v1137 v1139
                ite_done hinv28 hG with (eo_ite_true_rep _ hx_1137 h_v1140)
              · ite_branch hbv_1137
                step as ⟨e_v1141, he_v1141⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v1141 (by rw [he_v1141]; exact empty_args) hinv24 h64 as ⟨v1141, s25, hinv25, h_v1141⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping he_v1141 e_v1141
                step as ⟨e_v1142, he_v1142⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v1142 (by rw [he_v1142]; rfl) h_v1141 h_v7 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1142, s26, hinv26, h_v1142⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_v1141 he_v1142 e_v1142 v1141
                ite_done hinv26 hG with (eo_ite_false_rep _ hx_1137 h_v1142)
              · ite_branch hbv_1137
                ite_stuck hinv24 hG with hx_1137)
            store_step with h_ite_v1143 as ⟨v1143, s25, hinv25, h_v1143⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 dropping h_ite_v1143
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s25 1#u32 (1) (by scalar_tac) hinv25 h64 as ⟨v1144, s26, hinv26, h_v1144⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 h_v1136 h_v1143 dropping
            step as ⟨e_v1145, he_v1145⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s26 e_v1145 (by rw [he_v1145]; rfl) h_v1136 h_v1143 h_v1144 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1145, s27, hinv27, h_v1145⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 h_v1135 dropping h_v1136 h_v1143 h_v1144 he_v1145 e_v1145 v1136 v1143 v1144
            step as ⟨e_v1146, he_v1146⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s27 e_v1146 (by rw [he_v1146]; rfl) h_v1135 h_v1145 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1146, s28, hinv28, h_v1146⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1135 h_v1145 he_v1146 e_v1146 v1135 v1145
            store_step with ih.eo__24str_5fflatten s28 v1146 _ hinv28 h64 (hG.rem hrem) h_v1146 as ⟨v1147, s29, hinv29, h_v1147⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_v1146 v1146
            ite_done hinv29 hG with (eo_ite_false_rep _ hx_1120 h_v1147)
          · ite_branch hbv_1120
            ite_stuck hinv22 hG with hx_1120)
        store_step with h_ite_v1148 as ⟨v1148, s23, hinv23, h_v1148⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 h_v1119 dropping h_ite_v1148 hinv22 s22
        store_step with ih.eo__24str_5foverlap_5frec s23 v1119 v1148 _ _ hinv23 h64 (hG.rem hrem) h_v1119 h_v1148 as ⟨v1149, s24, hinv24, h_v1149⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 h_v1012 dropping h_v1119 h_v1148 hinv23 s23 v1119 v1148
        step as ⟨e_v1150, he_v1150⟩
        store_step with Store.builtin_spec_add s24 e_v1150 (by rw [he_v1150]; rfl) h_v1012 h_v1149 hinv24 h64 as ⟨v1150, s25, hinv25, h_v1150⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 h_v1011 dropping h_v1012 h_v1149 he_v1150 hinv24 e_v1150 s24 v1012 v1149
        store_step with Store.apply_mk_rep s25 v1011 v1150 _ _ hinv25 h64 h_v1011 h_v1150 as ⟨v1151, s26, hinv26, h_v1151⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v997 dropping h_v1011 h_v1150 hinv25 s25 v1011 v1150
        store_step with Store.apply_mk_rep s26 v997 v1151 _ _ hinv26 h64 h_v997 h_v1151 as ⟨v1152, s27, hinv27, h_v1152⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 dropping h_v1151 h_v997 hinv26 s26 v1151 v997
        step as ⟨e_v1153, he_v1153⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s27 e_v1153 (by rw [he_v1153]; exact empty_args) hinv27 h64 as ⟨v1153, s28, hinv28, h_v1153⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 dropping he_v1153 hinv27 e_v1153 s27
        step as ⟨e_v1154, he_v1154⟩
        store_step with CtorSpec.eo__40purify.construct s28 e_v1154 (by rw [he_v1154]; exact empty_args) hinv28 h64 as ⟨v1154, s29, hinv29, h_v1154⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 dropping he_v1154 hinv28 e_v1154 s28
        step as ⟨e_v1155, he_v1155⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s29 e_v1155 (by rw [he_v1155]; exact empty_args) hinv29 h64 as ⟨v1155, s30, hinv30, h_v1155⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 dropping he_v1155 hinv29 e_v1155 s29
        store_step with Store.apply_rep s30 v1155 v24 _ _ hinv30 h64 h_v1155 h_v24 (by ns_tac) (by ns_tac) as ⟨v1156, s31, hinv31, h_v1156⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 dropping h_v1155 hinv30 s30 v1155
        step as ⟨e_v1157, he_v1157⟩
        store_step with CtorSpec.eo_str_2elen.construct s31 e_v1157 (by rw [he_v1157]; exact empty_args) hinv31 h64 as ⟨v1157, s32, hinv32, h_v1157⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 dropping he_v1157 hinv31 e_v1157 s31
        step as ⟨e_v1158, he_v1158⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s32 e_v1158 (by rw [he_v1158]; exact empty_args) hinv32 h64 as ⟨v1158, s33, hinv33, h_v1158⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping he_v1158 hinv32 e_v1158 s32
        step as ⟨e_v1159, he_v1159⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s33 e_v1159 (by rw [he_v1159]; exact empty_args) hinv33 h64 as ⟨v1159, s34, hinv34, h_v1159⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping he_v1159 hinv33 e_v1159 s33
        have h_ite_v1166 := (show if_120_eo__24eo_5fprog_5fconcat_5fcprop s34 a0 v4 ⦃ r s' => s'.Inv ∧ s34.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_120_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s34
          rcases Store.boolean_value_term h_a0 with ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩ | ⟨hx_1160, hbv_1160⟩
          · ite_branch hbv_1160
            step as ⟨e_v1160, he_v1160⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s34 e_v1160 (by rw [he_v1160]; exact empty_args) hinv34 h64 as ⟨v1160, s35, hinv35, h_v1160⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping he_v1160 e_v1160
            step as ⟨e_v1161, he_v1161⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s35 e_v1161 (by rw [he_v1161]; exact empty_args) hinv35 h64 as ⟨v1161, s36, hinv36, h_v1161⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1160 dropping he_v1161 e_v1161
            step as ⟨e_v1162, he_v1162⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v1162 (by rw [he_v1162]; rfl) h_v1161 h_v4 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1162, s37, hinv37, h_v1162⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1160 dropping h_v1161 he_v1162 e_v1162 v1161
            step as ⟨e_v1163, he_v1163⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s37 e_v1163 (by rw [he_v1163]; rfl) h_v1160 h_v1162 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1163, s38, hinv38, h_v1163⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_v1160 h_v1162 he_v1163 e_v1163 v1160 v1162
            ite_done hinv38 hG with (eo_ite_true_rep _ hx_1160 h_v1163)
          · ite_branch hbv_1160
            step as ⟨e_v1164, he_v1164⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s34 e_v1164 (by rw [he_v1164]; exact empty_args) hinv34 h64 as ⟨v1164, s35, hinv35, h_v1164⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping he_v1164 e_v1164
            step as ⟨e_v1165, he_v1165⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s35 e_v1165 (by rw [he_v1165]; rfl) h_v1164 h_v4 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1165, s36, hinv36, h_v1165⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_v1164 he_v1165 e_v1165 v1164
            ite_done hinv36 hG with (eo_ite_false_rep _ hx_1160 h_v1165)
          · ite_branch hbv_1160
            ite_stuck hinv34 hG with hx_1160)
        store_step with h_ite_v1166 as ⟨v1166, s35, hinv35, h_v1166⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 dropping h_ite_v1166 hinv34 s34
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s35 0#u32 (0) (by scalar_tac) hinv35 h64 as ⟨v1167, s36, hinv36, h_v1167⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 h_v1159 h_v1166 dropping hinv35 s35
        step as ⟨e_v1168, he_v1168⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s36 e_v1168 (by rw [he_v1168]; rfl) h_v1159 h_v1166 h_v1167 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1168, s37, hinv37, h_v1168⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1158 dropping h_v1159 h_v1166 h_v1167 he_v1168 hinv36 e_v1168 s36 v1159 v1166 v1167
        store_step with Store.apply_mk_rep s37 v1158 v1168 _ _ hinv37 h64 h_v1158 h_v1168 as ⟨v1169, s38, hinv38, h_v1169⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1158 h_v1168 hinv37 s37 v1158 v1168
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by scalar_tac) hinv38 h64 as ⟨v1170, s39, hinv39, h_v1170⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1169 dropping hinv38 s38
        store_step with Store.apply_mk_rep s39 v1169 v1170 _ _ hinv39 h64 h_v1169 h_v1170 as ⟨v1171, s40, hinv40, h_v1171⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1169 h_v1170 hinv39 s39 v1169 v1170
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s40 1#u32 (1) (by scalar_tac) hinv40 h64 as ⟨v1172, s41, hinv41, h_v1172⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping hinv40 s40
        have h_ite_v1279 := (show if_133_eo__24eo_5fprog_5fconcat_5fcprop s41 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s41.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_133_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s41
          rcases Store.boolean_value_term h_a0 with ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩ | ⟨hx_1173, hbv_1173⟩
          · ite_branch hbv_1173
            step as ⟨e_v1173, he_v1173⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v1173 (by rw [he_v1173]; exact empty_args) hinv41 h64 as ⟨v1173, s42, hinv42, h_v1173⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping he_v1173 e_v1173
            step as ⟨e_v1174, he_v1174⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v1174 (by rw [he_v1174]; exact empty_args) hinv42 h64 as ⟨v1174, s43, hinv43, h_v1174⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping he_v1174 e_v1174
            have h_ite_v1223 := (show if_126_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_126_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s43
              rcases Store.boolean_value_term h_a0 with ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩ | ⟨hx_1175, hbv_1175⟩
              · ite_branch hbv_1175
                step as ⟨e_v1175, he_v1175⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1175 (by rw [he_v1175]; exact empty_args) hinv43 h64 as ⟨v1175, s44, hinv44, h_v1175⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping he_v1175 e_v1175
                have h_ite_v1182 := (show if_121_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_121_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s44
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩ | ⟨hx_1176, hbv_1176⟩
                  · ite_branch hbv_1176
                    step as ⟨e_v1176, he_v1176⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1176 (by rw [he_v1176]; exact empty_args) hinv44 h64 as ⟨v1176, s45, hinv45, h_v1176⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping he_v1176 e_v1176
                    step as ⟨e_v1177, he_v1177⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v1177 (by rw [he_v1177]; exact empty_args) hinv45 h64 as ⟨v1177, s46, hinv46, h_v1177⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1176 dropping he_v1177 e_v1177
                    step as ⟨e_v1178, he_v1178⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1178 (by rw [he_v1178]; rfl) h_v1177 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1178, s47, hinv47, h_v1178⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1176 dropping h_v1177 he_v1178 e_v1178 v1177
                    step as ⟨e_v1179, he_v1179⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1179 (by rw [he_v1179]; rfl) h_v1176 h_v1178 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1179, s48, hinv48, h_v1179⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_v1176 h_v1178 he_v1179 e_v1179 v1176 v1178
                    ite_done hinv48 hG with (eo_ite_true_rep _ hx_1176 h_v1179)
                  · ite_branch hbv_1176
                    step as ⟨e_v1180, he_v1180⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1180 (by rw [he_v1180]; exact empty_args) hinv44 h64 as ⟨v1180, s45, hinv45, h_v1180⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping he_v1180 e_v1180
                    step as ⟨e_v1181, he_v1181⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1181 (by rw [he_v1181]; rfl) h_v1180 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1181, s46, hinv46, h_v1181⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_v1180 he_v1181 e_v1181 v1180
                    ite_done hinv46 hG with (eo_ite_false_rep _ hx_1176 h_v1181)
                  · ite_branch hbv_1176
                    ite_stuck hinv44 hG with hx_1176)
                store_step with h_ite_v1182 as ⟨v1182, s45, hinv45, h_v1182⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 dropping h_ite_v1182
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v1183, s46, hinv46, h_v1183⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1175 h_v1182 dropping
                step as ⟨e_v1184, he_v1184⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1184 (by rw [he_v1184]; rfl) h_v1175 h_v1182 h_v1183 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1184, s47, hinv47, h_v1184⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1175 h_v1182 h_v1183 he_v1184 e_v1184 v1175 v1182 v1183
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by scalar_tac) hinv47 h64 as ⟨v1185, s48, hinv48, h_v1185⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 dropping
                step as ⟨e_v1186, he_v1186⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1186 (by rw [he_v1186]; exact empty_args) hinv48 h64 as ⟨v1186, s49, hinv49, h_v1186⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping he_v1186 e_v1186
                have h_ite_v1193 := (show if_122_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_122_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s49
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩ | ⟨hx_1187, hbv_1187⟩
                  · ite_branch hbv_1187
                    step as ⟨e_v1187, he_v1187⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1187 (by rw [he_v1187]; exact empty_args) hinv49 h64 as ⟨v1187, s50, hinv50, h_v1187⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping he_v1187 e_v1187
                    step as ⟨e_v1188, he_v1188⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v1188 (by rw [he_v1188]; exact empty_args) hinv50 h64 as ⟨v1188, s51, hinv51, h_v1188⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping he_v1188 e_v1188
                    step as ⟨e_v1189, he_v1189⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1189 (by rw [he_v1189]; rfl) h_v1188 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1189, s52, hinv52, h_v1189⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1187 dropping h_v1188 he_v1189 e_v1189 v1188
                    step as ⟨e_v1190, he_v1190⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1190 (by rw [he_v1190]; rfl) h_v1187 h_v1189 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1190, s53, hinv53, h_v1190⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1187 h_v1189 he_v1190 e_v1190 v1187 v1189
                    ite_done hinv53 hG with (eo_ite_true_rep _ hx_1187 h_v1190)
                  · ite_branch hbv_1187
                    step as ⟨e_v1191, he_v1191⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1191 (by rw [he_v1191]; exact empty_args) hinv49 h64 as ⟨v1191, s50, hinv50, h_v1191⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping he_v1191 e_v1191
                    step as ⟨e_v1192, he_v1192⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1192 (by rw [he_v1192]; rfl) h_v1191 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1192, s51, hinv51, h_v1192⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_v1191 he_v1192 e_v1192 v1191
                    ite_done hinv51 hG with (eo_ite_false_rep _ hx_1187 h_v1192)
                  · ite_branch hbv_1187
                    ite_stuck hinv49 hG with hx_1187)
                store_step with h_ite_v1193 as ⟨v1193, s50, hinv50, h_v1193⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 dropping h_ite_v1193
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v1194, s51, hinv51, h_v1194⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1186 h_v1193 dropping
                step as ⟨e_v1195, he_v1195⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1195 (by rw [he_v1195]; rfl) h_v1186 h_v1193 h_v1194 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1195, s52, hinv52, h_v1195⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1186 h_v1193 h_v1194 he_v1195 e_v1195 v1186 v1193 v1194
                step as ⟨e_v1196, he_v1196⟩
                store_step with Store.builtin_spec_len s52 e_v1196 (by rw [he_v1196]; rfl) h_v1195 hinv52 h64 as ⟨v1196, s53, hinv53, h_v1196⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1195 he_v1196 e_v1196 v1195
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s53 2#u32 (-2) (by scalar_tac) hinv53 h64 as ⟨v1197, s54, hinv54, h_v1197⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 h_v1196 dropping
                step as ⟨e_v1198, he_v1198⟩
                store_step with Store.builtin_spec_add s54 e_v1198 (by rw [he_v1198]; rfl) h_v1196 h_v1197 hinv54 h64 as ⟨v1198, s55, hinv55, h_v1198⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1184 h_v1185 dropping h_v1196 h_v1197 he_v1198 e_v1198 v1196 v1197
                step as ⟨e_v1199, he_v1199⟩
                store_step with Store.builtin_spec_extract s55 e_v1199 (by rw [he_v1199]; rfl) h_v1184 h_v1185 h_v1198 hinv55 h64 as ⟨v1199, s56, hinv56, h_v1199⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1184 h_v1185 h_v1198 he_v1199 e_v1199 v1184 v1185 v1198
                ite_done hinv56 hG with (eo_ite_true_rep _ hx_1175 h_v1199)
              · ite_branch hbv_1175
                step as ⟨e_v1200, he_v1200⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1200 (by rw [he_v1200]; exact empty_args) hinv43 h64 as ⟨v1200, s44, hinv44, h_v1200⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping he_v1200 e_v1200
                have h_ite_v1207 := (show if_123_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v4 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_123_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s44
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩ | ⟨hx_1201, hbv_1201⟩
                  · ite_branch hbv_1201
                    step as ⟨e_v1201, he_v1201⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1201 (by rw [he_v1201]; exact empty_args) hinv44 h64 as ⟨v1201, s45, hinv45, h_v1201⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping he_v1201 e_v1201
                    step as ⟨e_v1202, he_v1202⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v1202 (by rw [he_v1202]; exact empty_args) hinv45 h64 as ⟨v1202, s46, hinv46, h_v1202⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1201 dropping he_v1202 e_v1202
                    step as ⟨e_v1203, he_v1203⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1203 (by rw [he_v1203]; rfl) h_v1202 h_v4 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1203, s47, hinv47, h_v1203⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1201 dropping h_v1202 he_v1203 e_v1203 v1202
                    step as ⟨e_v1204, he_v1204⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1204 (by rw [he_v1204]; rfl) h_v1201 h_v1203 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1204, s48, hinv48, h_v1204⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_v1201 h_v1203 he_v1204 e_v1204 v1201 v1203
                    ite_done hinv48 hG with (eo_ite_true_rep _ hx_1201 h_v1204)
                  · ite_branch hbv_1201
                    step as ⟨e_v1205, he_v1205⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1205 (by rw [he_v1205]; exact empty_args) hinv44 h64 as ⟨v1205, s45, hinv45, h_v1205⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping he_v1205 e_v1205
                    step as ⟨e_v1206, he_v1206⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1206 (by rw [he_v1206]; rfl) h_v1205 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1206, s46, hinv46, h_v1206⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_v1205 he_v1206 e_v1206 v1205
                    ite_done hinv46 hG with (eo_ite_false_rep _ hx_1201 h_v1206)
                  · ite_branch hbv_1201
                    ite_stuck hinv44 hG with hx_1201)
                store_step with h_ite_v1207 as ⟨v1207, s45, hinv45, h_v1207⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 dropping h_ite_v1207
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s45 0#u32 (0) (by scalar_tac) hinv45 h64 as ⟨v1208, s46, hinv46, h_v1208⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1200 h_v1207 dropping
                step as ⟨e_v1209, he_v1209⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1209 (by rw [he_v1209]; rfl) h_v1200 h_v1207 h_v1208 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1209, s47, hinv47, h_v1209⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1200 h_v1207 h_v1208 he_v1209 e_v1209 v1200 v1207 v1208
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s47 1#u32 (1) (by scalar_tac) hinv47 h64 as ⟨v1210, s48, hinv48, h_v1210⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 dropping
                step as ⟨e_v1211, he_v1211⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1211 (by rw [he_v1211]; exact empty_args) hinv48 h64 as ⟨v1211, s49, hinv49, h_v1211⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping he_v1211 e_v1211
                have h_ite_v1218 := (show if_124_eo__24eo_5fprog_5fconcat_5fcprop s49 a0 v4 ⦃ r s' => s'.Inv ∧ s49.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_124_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s49
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩ | ⟨hx_1212, hbv_1212⟩
                  · ite_branch hbv_1212
                    step as ⟨e_v1212, he_v1212⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1212 (by rw [he_v1212]; exact empty_args) hinv49 h64 as ⟨v1212, s50, hinv50, h_v1212⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping he_v1212 e_v1212
                    step as ⟨e_v1213, he_v1213⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v1213 (by rw [he_v1213]; exact empty_args) hinv50 h64 as ⟨v1213, s51, hinv51, h_v1213⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping he_v1213 e_v1213
                    step as ⟨e_v1214, he_v1214⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v1214 (by rw [he_v1214]; rfl) h_v1213 h_v4 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1214, s52, hinv52, h_v1214⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1212 dropping h_v1213 he_v1214 e_v1214 v1213
                    step as ⟨e_v1215, he_v1215⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1215 (by rw [he_v1215]; rfl) h_v1212 h_v1214 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1215, s53, hinv53, h_v1215⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1212 h_v1214 he_v1215 e_v1215 v1212 v1214
                    ite_done hinv53 hG with (eo_ite_true_rep _ hx_1212 h_v1215)
                  · ite_branch hbv_1212
                    step as ⟨e_v1216, he_v1216⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1216 (by rw [he_v1216]; exact empty_args) hinv49 h64 as ⟨v1216, s50, hinv50, h_v1216⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping he_v1216 e_v1216
                    step as ⟨e_v1217, he_v1217⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1217 (by rw [he_v1217]; rfl) h_v1216 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1217, s51, hinv51, h_v1217⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_v1216 he_v1217 e_v1217 v1216
                    ite_done hinv51 hG with (eo_ite_false_rep _ hx_1212 h_v1217)
                  · ite_branch hbv_1212
                    ite_stuck hinv49 hG with hx_1212)
                store_step with h_ite_v1218 as ⟨v1218, s50, hinv50, h_v1218⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 dropping h_ite_v1218
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s50 0#u32 (0) (by scalar_tac) hinv50 h64 as ⟨v1219, s51, hinv51, h_v1219⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 h_v1211 h_v1218 dropping
                step as ⟨e_v1220, he_v1220⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1220 (by rw [he_v1220]; rfl) h_v1211 h_v1218 h_v1219 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1220, s52, hinv52, h_v1220⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1211 h_v1218 h_v1219 he_v1220 e_v1220 v1211 v1218 v1219
                step as ⟨e_v1221, he_v1221⟩
                store_step with Store.builtin_spec_len s52 e_v1221 (by rw [he_v1221]; rfl) h_v1220 hinv52 h64 as ⟨v1221, s53, hinv53, h_v1221⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 h_v1209 h_v1210 dropping h_v1220 he_v1221 e_v1221 v1220
                step as ⟨e_v1222, he_v1222⟩
                store_step with Store.builtin_spec_extract s53 e_v1222 (by rw [he_v1222]; rfl) h_v1209 h_v1210 h_v1221 hinv53 h64 as ⟨v1222, s54, hinv54, h_v1222⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_v1209 h_v1210 h_v1221 he_v1222 e_v1222 v1209 v1210 v1221
                ite_done hinv54 hG with (eo_ite_false_rep _ hx_1175 h_v1222)
              · ite_branch hbv_1175
                ite_stuck hinv43 hG with hx_1175)
            store_step with h_ite_v1223 as ⟨v1223, s44, hinv44, h_v1223⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 h_v1174 dropping h_ite_v1223
            step as ⟨e_v1224, he_v1224⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1224 (by rw [he_v1224]; rfl) h_v1174 h_v1223 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1224, s45, hinv45, h_v1224⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping h_v1174 h_v1223 he_v1224 e_v1224 v1174 v1223
            store_step with ih.eo__24str_5fflatten s45 v1224 _ hinv45 h64 (hG.rem hrem) h_v1224 as ⟨v1225, s46, hinv46, h_v1225⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1173 dropping h_v1224 v1224
            step as ⟨e_v1226, he_v1226⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1226 (by rw [he_v1226]; rfl) h_v1173 h_v1225 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1226, s47, hinv47, h_v1226⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1173 h_v1225 he_v1226 e_v1226 v1173 v1225
            ite_done hinv47 hG with (eo_ite_true_rep _ hx_1173 h_v1226)
          · ite_branch hbv_1173
            step as ⟨e_v1227, he_v1227⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s41 e_v1227 (by rw [he_v1227]; exact empty_args) hinv41 h64 as ⟨v1227, s42, hinv42, h_v1227⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping he_v1227 e_v1227
            have h_ite_v1276 := (show if_132_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_132_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s42
              rcases Store.boolean_value_term h_a0 with ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩ | ⟨hx_1228, hbv_1228⟩
              · ite_branch hbv_1228
                step as ⟨e_v1228, he_v1228⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v1228 (by rw [he_v1228]; exact empty_args) hinv42 h64 as ⟨v1228, s43, hinv43, h_v1228⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping he_v1228 e_v1228
                have h_ite_v1235 := (show if_127_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_127_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s43
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩ | ⟨hx_1229, hbv_1229⟩
                  · ite_branch hbv_1229
                    step as ⟨e_v1229, he_v1229⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1229 (by rw [he_v1229]; exact empty_args) hinv43 h64 as ⟨v1229, s44, hinv44, h_v1229⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping he_v1229 e_v1229
                    step as ⟨e_v1230, he_v1230⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1230 (by rw [he_v1230]; exact empty_args) hinv44 h64 as ⟨v1230, s45, hinv45, h_v1230⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1229 dropping he_v1230 e_v1230
                    step as ⟨e_v1231, he_v1231⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1231 (by rw [he_v1231]; rfl) h_v1230 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1231, s46, hinv46, h_v1231⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1229 dropping h_v1230 he_v1231 e_v1231 v1230
                    step as ⟨e_v1232, he_v1232⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1232 (by rw [he_v1232]; rfl) h_v1229 h_v1231 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1232, s47, hinv47, h_v1232⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_v1229 h_v1231 he_v1232 e_v1232 v1229 v1231
                    ite_done hinv47 hG with (eo_ite_true_rep _ hx_1229 h_v1232)
                  · ite_branch hbv_1229
                    step as ⟨e_v1233, he_v1233⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1233 (by rw [he_v1233]; exact empty_args) hinv43 h64 as ⟨v1233, s44, hinv44, h_v1233⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping he_v1233 e_v1233
                    step as ⟨e_v1234, he_v1234⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1234 (by rw [he_v1234]; rfl) h_v1233 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1234, s45, hinv45, h_v1234⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_v1233 he_v1234 e_v1234 v1233
                    ite_done hinv45 hG with (eo_ite_false_rep _ hx_1229 h_v1234)
                  · ite_branch hbv_1229
                    ite_stuck hinv43 hG with hx_1229)
                store_step with h_ite_v1235 as ⟨v1235, s44, hinv44, h_v1235⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 dropping h_ite_v1235
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v1236, s45, hinv45, h_v1236⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1228 h_v1235 dropping
                step as ⟨e_v1237, he_v1237⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1237 (by rw [he_v1237]; rfl) h_v1228 h_v1235 h_v1236 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1237, s46, hinv46, h_v1237⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1228 h_v1235 h_v1236 he_v1237 e_v1237 v1228 v1235 v1236
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s46 0#u32 (0) (by scalar_tac) hinv46 h64 as ⟨v1238, s47, hinv47, h_v1238⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 dropping
                step as ⟨e_v1239, he_v1239⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v1239 (by rw [he_v1239]; exact empty_args) hinv47 h64 as ⟨v1239, s48, hinv48, h_v1239⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping he_v1239 e_v1239
                have h_ite_v1246 := (show if_128_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_128_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s48
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩ | ⟨hx_1240, hbv_1240⟩
                  · ite_branch hbv_1240
                    step as ⟨e_v1240, he_v1240⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1240 (by rw [he_v1240]; exact empty_args) hinv48 h64 as ⟨v1240, s49, hinv49, h_v1240⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping he_v1240 e_v1240
                    step as ⟨e_v1241, he_v1241⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1241 (by rw [he_v1241]; exact empty_args) hinv49 h64 as ⟨v1241, s50, hinv50, h_v1241⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping he_v1241 e_v1241
                    step as ⟨e_v1242, he_v1242⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1242 (by rw [he_v1242]; rfl) h_v1241 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1242, s51, hinv51, h_v1242⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1240 dropping h_v1241 he_v1242 e_v1242 v1241
                    step as ⟨e_v1243, he_v1243⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1243 (by rw [he_v1243]; rfl) h_v1240 h_v1242 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1243, s52, hinv52, h_v1243⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1240 h_v1242 he_v1243 e_v1243 v1240 v1242
                    ite_done hinv52 hG with (eo_ite_true_rep _ hx_1240 h_v1243)
                  · ite_branch hbv_1240
                    step as ⟨e_v1244, he_v1244⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1244 (by rw [he_v1244]; exact empty_args) hinv48 h64 as ⟨v1244, s49, hinv49, h_v1244⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping he_v1244 e_v1244
                    step as ⟨e_v1245, he_v1245⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1245 (by rw [he_v1245]; rfl) h_v1244 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1245, s50, hinv50, h_v1245⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_v1244 he_v1245 e_v1245 v1244
                    ite_done hinv50 hG with (eo_ite_false_rep _ hx_1240 h_v1245)
                  · ite_branch hbv_1240
                    ite_stuck hinv48 hG with hx_1240)
                store_step with h_ite_v1246 as ⟨v1246, s49, hinv49, h_v1246⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 dropping h_ite_v1246
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v1247, s50, hinv50, h_v1247⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1239 h_v1246 dropping
                step as ⟨e_v1248, he_v1248⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1248 (by rw [he_v1248]; rfl) h_v1239 h_v1246 h_v1247 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1248, s51, hinv51, h_v1248⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1239 h_v1246 h_v1247 he_v1248 e_v1248 v1239 v1246 v1247
                step as ⟨e_v1249, he_v1249⟩
                store_step with Store.builtin_spec_len s51 e_v1249 (by rw [he_v1249]; rfl) h_v1248 hinv51 h64 as ⟨v1249, s52, hinv52, h_v1249⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1248 he_v1249 e_v1249 v1248
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s52 2#u32 (-2) (by scalar_tac) hinv52 h64 as ⟨v1250, s53, hinv53, h_v1250⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 h_v1249 dropping
                step as ⟨e_v1251, he_v1251⟩
                store_step with Store.builtin_spec_add s53 e_v1251 (by rw [he_v1251]; rfl) h_v1249 h_v1250 hinv53 h64 as ⟨v1251, s54, hinv54, h_v1251⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1237 h_v1238 dropping h_v1249 h_v1250 he_v1251 e_v1251 v1249 v1250
                step as ⟨e_v1252, he_v1252⟩
                store_step with Store.builtin_spec_extract s54 e_v1252 (by rw [he_v1252]; rfl) h_v1237 h_v1238 h_v1251 hinv54 h64 as ⟨v1252, s55, hinv55, h_v1252⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1237 h_v1238 h_v1251 he_v1252 e_v1252 v1237 v1238 v1251
                ite_done hinv55 hG with (eo_ite_true_rep _ hx_1228 h_v1252)
              · ite_branch hbv_1228
                step as ⟨e_v1253, he_v1253⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v1253 (by rw [he_v1253]; exact empty_args) hinv42 h64 as ⟨v1253, s43, hinv43, h_v1253⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping he_v1253 e_v1253
                have h_ite_v1260 := (show if_129_eo__24eo_5fprog_5fconcat_5fcprop s43 a0 v4 ⦃ r s' => s'.Inv ∧ s43.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_129_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s43
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩ | ⟨hx_1254, hbv_1254⟩
                  · ite_branch hbv_1254
                    step as ⟨e_v1254, he_v1254⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1254 (by rw [he_v1254]; exact empty_args) hinv43 h64 as ⟨v1254, s44, hinv44, h_v1254⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping he_v1254 e_v1254
                    step as ⟨e_v1255, he_v1255⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1255 (by rw [he_v1255]; exact empty_args) hinv44 h64 as ⟨v1255, s45, hinv45, h_v1255⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1254 dropping he_v1255 e_v1255
                    step as ⟨e_v1256, he_v1256⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1256 (by rw [he_v1256]; rfl) h_v1255 h_v4 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1256, s46, hinv46, h_v1256⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1254 dropping h_v1255 he_v1256 e_v1256 v1255
                    step as ⟨e_v1257, he_v1257⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1257 (by rw [he_v1257]; rfl) h_v1254 h_v1256 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1257, s47, hinv47, h_v1257⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_v1254 h_v1256 he_v1257 e_v1257 v1254 v1256
                    ite_done hinv47 hG with (eo_ite_true_rep _ hx_1254 h_v1257)
                  · ite_branch hbv_1254
                    step as ⟨e_v1258, he_v1258⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1258 (by rw [he_v1258]; exact empty_args) hinv43 h64 as ⟨v1258, s44, hinv44, h_v1258⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping he_v1258 e_v1258
                    step as ⟨e_v1259, he_v1259⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s44 e_v1259 (by rw [he_v1259]; rfl) h_v1258 h_v4 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1259, s45, hinv45, h_v1259⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_v1258 he_v1259 e_v1259 v1258
                    ite_done hinv45 hG with (eo_ite_false_rep _ hx_1254 h_v1259)
                  · ite_branch hbv_1254
                    ite_stuck hinv43 hG with hx_1254)
                store_step with h_ite_v1260 as ⟨v1260, s44, hinv44, h_v1260⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 dropping h_ite_v1260
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v1261, s45, hinv45, h_v1261⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1253 h_v1260 dropping
                step as ⟨e_v1262, he_v1262⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s45 e_v1262 (by rw [he_v1262]; rfl) h_v1253 h_v1260 h_v1261 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1262, s46, hinv46, h_v1262⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1253 h_v1260 h_v1261 he_v1262 e_v1262 v1253 v1260 v1261
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by scalar_tac) hinv46 h64 as ⟨v1263, s47, hinv47, h_v1263⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 dropping
                step as ⟨e_v1264, he_v1264⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v1264 (by rw [he_v1264]; exact empty_args) hinv47 h64 as ⟨v1264, s48, hinv48, h_v1264⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping he_v1264 e_v1264
                have h_ite_v1271 := (show if_130_eo__24eo_5fprog_5fconcat_5fcprop s48 a0 v4 ⦃ r s' => s'.Inv ∧ s48.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_130_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s48
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩ | ⟨hx_1265, hbv_1265⟩
                  · ite_branch hbv_1265
                    step as ⟨e_v1265, he_v1265⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1265 (by rw [he_v1265]; exact empty_args) hinv48 h64 as ⟨v1265, s49, hinv49, h_v1265⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping he_v1265 e_v1265
                    step as ⟨e_v1266, he_v1266⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1266 (by rw [he_v1266]; exact empty_args) hinv49 h64 as ⟨v1266, s50, hinv50, h_v1266⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping he_v1266 e_v1266
                    step as ⟨e_v1267, he_v1267⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1267 (by rw [he_v1267]; rfl) h_v1266 h_v4 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1267, s51, hinv51, h_v1267⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1265 dropping h_v1266 he_v1267 e_v1267 v1266
                    step as ⟨e_v1268, he_v1268⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s51 e_v1268 (by rw [he_v1268]; rfl) h_v1265 h_v1267 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1268, s52, hinv52, h_v1268⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1265 h_v1267 he_v1268 e_v1268 v1265 v1267
                    ite_done hinv52 hG with (eo_ite_true_rep _ hx_1265 h_v1268)
                  · ite_branch hbv_1265
                    step as ⟨e_v1269, he_v1269⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1269 (by rw [he_v1269]; exact empty_args) hinv48 h64 as ⟨v1269, s49, hinv49, h_v1269⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping he_v1269 e_v1269
                    step as ⟨e_v1270, he_v1270⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s49 e_v1270 (by rw [he_v1270]; rfl) h_v1269 h_v4 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1270, s50, hinv50, h_v1270⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_v1269 he_v1270 e_v1270 v1269
                    ite_done hinv50 hG with (eo_ite_false_rep _ hx_1265 h_v1270)
                  · ite_branch hbv_1265
                    ite_stuck hinv48 hG with hx_1265)
                store_step with h_ite_v1271 as ⟨v1271, s49, hinv49, h_v1271⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 dropping h_ite_v1271
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s49 0#u32 (0) (by scalar_tac) hinv49 h64 as ⟨v1272, s50, hinv50, h_v1272⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 h_v1264 h_v1271 dropping
                step as ⟨e_v1273, he_v1273⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1273 (by rw [he_v1273]; rfl) h_v1264 h_v1271 h_v1272 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1273, s51, hinv51, h_v1273⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping h_v1264 h_v1271 h_v1272 he_v1273 e_v1273 v1264 v1271 v1272
                step as ⟨e_v1274, he_v1274⟩
                store_step with Store.builtin_spec_len s51 e_v1274 (by rw [he_v1274]; rfl) h_v1273 hinv51 h64 as ⟨v1274, s52, hinv52, h_v1274⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 h_v1262 h_v1263 dropping h_v1273 he_v1274 e_v1274 v1273
                step as ⟨e_v1275, he_v1275⟩
                store_step with Store.builtin_spec_extract s52 e_v1275 (by rw [he_v1275]; rfl) h_v1262 h_v1263 h_v1274 hinv52 h64 as ⟨v1275, s53, hinv53, h_v1275⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_v1262 h_v1263 h_v1274 he_v1275 e_v1275 v1262 v1263 v1274
                ite_done hinv53 hG with (eo_ite_false_rep _ hx_1228 h_v1275)
              · ite_branch hbv_1228
                ite_stuck hinv42 hG with hx_1228)
            store_step with h_ite_v1276 as ⟨v1276, s43, hinv43, h_v1276⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1227 dropping h_ite_v1276
            step as ⟨e_v1277, he_v1277⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s43 e_v1277 (by rw [he_v1277]; rfl) h_v1227 h_v1276 hinv43 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1277, s44, hinv44, h_v1277⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1227 h_v1276 he_v1277 e_v1277 v1227 v1276
            store_step with ih.eo__24str_5fflatten s44 v1277 _ hinv44 h64 (hG.rem hrem) h_v1277 as ⟨v1278, s45, hinv45, h_v1278⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1277 v1277
            ite_done hinv45 hG with (eo_ite_false_rep _ hx_1173 h_v1278)
          · ite_branch hbv_1173
            ite_stuck hinv41 hG with hx_1173)
        store_step with h_ite_v1279 as ⟨v1279, s42, hinv42, h_v1279⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_ite_v1279 hinv41 s41
        have h_ite_v1308 := (show if_136_eo__24eo_5fprog_5fconcat_5fcprop s42 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_136_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s42
          rcases Store.boolean_value_term h_a0 with ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩ | ⟨hx_1280, hbv_1280⟩
          · ite_branch hbv_1280
            step as ⟨e_v1280, he_v1280⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v1280 (by rw [he_v1280]; exact empty_args) hinv42 h64 as ⟨v1280, s43, hinv43, h_v1280⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping he_v1280 e_v1280
            step as ⟨e_v1281, he_v1281⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1281 (by rw [he_v1281]; exact empty_args) hinv43 h64 as ⟨v1281, s44, hinv44, h_v1281⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping he_v1281 e_v1281
            step as ⟨e_v1282, he_v1282⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1282 (by rw [he_v1282]; exact empty_args) hinv44 h64 as ⟨v1282, s45, hinv45, h_v1282⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 dropping he_v1282 e_v1282
            have h_ite_v1289 := (show if_134_eo__24eo_5fprog_5fconcat_5fcprop s45 a0 v7 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_134_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s45
              rcases Store.boolean_value_term h_a0 with ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩ | ⟨hx_1283, hbv_1283⟩
              · ite_branch hbv_1283
                step as ⟨e_v1283, he_v1283⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v1283 (by rw [he_v1283]; exact empty_args) hinv45 h64 as ⟨v1283, s46, hinv46, h_v1283⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping he_v1283 e_v1283
                step as ⟨e_v1284, he_v1284⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v1284 (by rw [he_v1284]; exact empty_args) hinv46 h64 as ⟨v1284, s47, hinv47, h_v1284⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1283 dropping he_v1284 e_v1284
                step as ⟨e_v1285, he_v1285⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1285 (by rw [he_v1285]; rfl) h_v1284 h_v7 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1285, s48, hinv48, h_v1285⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1283 dropping h_v1284 he_v1285 e_v1285 v1284
                step as ⟨e_v1286, he_v1286⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v1286 (by rw [he_v1286]; rfl) h_v1283 h_v1285 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1286, s49, hinv49, h_v1286⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_v1283 h_v1285 he_v1286 e_v1286 v1283 v1285
                ite_done hinv49 hG with (eo_ite_true_rep _ hx_1283 h_v1286)
              · ite_branch hbv_1283
                step as ⟨e_v1287, he_v1287⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v1287 (by rw [he_v1287]; exact empty_args) hinv45 h64 as ⟨v1287, s46, hinv46, h_v1287⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping he_v1287 e_v1287
                step as ⟨e_v1288, he_v1288⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1288 (by rw [he_v1288]; rfl) h_v1287 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1288, s47, hinv47, h_v1288⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_v1287 he_v1288 e_v1288 v1287
                ite_done hinv47 hG with (eo_ite_false_rep _ hx_1283 h_v1288)
              · ite_branch hbv_1283
                ite_stuck hinv45 hG with hx_1283)
            store_step with h_ite_v1289 as ⟨v1289, s46, hinv46, h_v1289⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 dropping h_ite_v1289
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s46 1#u32 (1) (by scalar_tac) hinv46 h64 as ⟨v1290, s47, hinv47, h_v1290⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 h_v1282 h_v1289 dropping
            step as ⟨e_v1291, he_v1291⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1291 (by rw [he_v1291]; rfl) h_v1282 h_v1289 h_v1290 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1291, s48, hinv48, h_v1291⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 h_v1281 dropping h_v1282 h_v1289 h_v1290 he_v1291 e_v1291 v1282 v1289 v1290
            step as ⟨e_v1292, he_v1292⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v1292 (by rw [he_v1292]; rfl) h_v1281 h_v1291 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1292, s49, hinv49, h_v1292⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping h_v1281 h_v1291 he_v1292 e_v1292 v1281 v1291
            store_step with ih.eo__24str_5fflatten s49 v1292 _ hinv49 h64 (hG.rem hrem) h_v1292 as ⟨v1293, s50, hinv50, h_v1293⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1280 dropping h_v1292 v1292
            step as ⟨e_v1294, he_v1294⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v1294 (by rw [he_v1294]; rfl) h_v1280 h_v1293 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1294, s51, hinv51, h_v1294⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1280 h_v1293 he_v1294 e_v1294 v1280 v1293
            ite_done hinv51 hG with (eo_ite_true_rep _ hx_1280 h_v1294)
          · ite_branch hbv_1280
            step as ⟨e_v1295, he_v1295⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v1295 (by rw [he_v1295]; exact empty_args) hinv42 h64 as ⟨v1295, s43, hinv43, h_v1295⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping he_v1295 e_v1295
            step as ⟨e_v1296, he_v1296⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s43 e_v1296 (by rw [he_v1296]; exact empty_args) hinv43 h64 as ⟨v1296, s44, hinv44, h_v1296⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 dropping he_v1296 e_v1296
            have h_ite_v1303 := (show if_135_eo__24eo_5fprog_5fconcat_5fcprop s44 a0 v7 ⦃ r s' => s'.Inv ∧ s44.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_135_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s44
              rcases Store.boolean_value_term h_a0 with ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩ | ⟨hx_1297, hbv_1297⟩
              · ite_branch hbv_1297
                step as ⟨e_v1297, he_v1297⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1297 (by rw [he_v1297]; exact empty_args) hinv44 h64 as ⟨v1297, s45, hinv45, h_v1297⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping he_v1297 e_v1297
                step as ⟨e_v1298, he_v1298⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v1298 (by rw [he_v1298]; exact empty_args) hinv45 h64 as ⟨v1298, s46, hinv46, h_v1298⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1297 dropping he_v1298 e_v1298
                step as ⟨e_v1299, he_v1299⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v1299 (by rw [he_v1299]; rfl) h_v1298 h_v7 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1299, s47, hinv47, h_v1299⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1297 dropping h_v1298 he_v1299 e_v1299 v1298
                step as ⟨e_v1300, he_v1300⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v1300 (by rw [he_v1300]; rfl) h_v1297 h_v1299 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1300, s48, hinv48, h_v1300⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_v1297 h_v1299 he_v1300 e_v1300 v1297 v1299
                ite_done hinv48 hG with (eo_ite_true_rep _ hx_1297 h_v1300)
              · ite_branch hbv_1297
                step as ⟨e_v1301, he_v1301⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v1301 (by rw [he_v1301]; exact empty_args) hinv44 h64 as ⟨v1301, s45, hinv45, h_v1301⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping he_v1301 e_v1301
                step as ⟨e_v1302, he_v1302⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s45 e_v1302 (by rw [he_v1302]; rfl) h_v1301 h_v7 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1302, s46, hinv46, h_v1302⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_v1301 he_v1302 e_v1302 v1301
                ite_done hinv46 hG with (eo_ite_false_rep _ hx_1297 h_v1302)
              · ite_branch hbv_1297
                ite_stuck hinv44 hG with hx_1297)
            store_step with h_ite_v1303 as ⟨v1303, s45, hinv45, h_v1303⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 dropping h_ite_v1303
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s45 1#u32 (1) (by scalar_tac) hinv45 h64 as ⟨v1304, s46, hinv46, h_v1304⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 h_v1296 h_v1303 dropping
            step as ⟨e_v1305, he_v1305⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s46 e_v1305 (by rw [he_v1305]; rfl) h_v1296 h_v1303 h_v1304 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1305, s47, hinv47, h_v1305⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 h_v1295 dropping h_v1296 h_v1303 h_v1304 he_v1305 e_v1305 v1296 v1303 v1304
            step as ⟨e_v1306, he_v1306⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v1306 (by rw [he_v1306]; rfl) h_v1295 h_v1305 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1306, s48, hinv48, h_v1306⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1295 h_v1305 he_v1306 e_v1306 v1295 v1305
            store_step with ih.eo__24str_5fflatten s48 v1306 _ hinv48 h64 (hG.rem hrem) h_v1306 as ⟨v1307, s49, hinv49, h_v1307⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_v1306 v1306
            ite_done hinv49 hG with (eo_ite_false_rep _ hx_1280 h_v1307)
          · ite_branch hbv_1280
            ite_stuck hinv42 hG with hx_1280)
        store_step with h_ite_v1308 as ⟨v1308, s43, hinv43, h_v1308⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 h_v1279 dropping h_ite_v1308 hinv42 s42
        store_step with ih.eo__24str_5foverlap_5frec s43 v1279 v1308 _ _ hinv43 h64 (hG.rem hrem) h_v1279 h_v1308 as ⟨v1309, s44, hinv44, h_v1309⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 h_v1172 dropping h_v1279 h_v1308 hinv43 s43 v1279 v1308
        step as ⟨e_v1310, he_v1310⟩
        store_step with Store.builtin_spec_add s44 e_v1310 (by rw [he_v1310]; rfl) h_v1172 h_v1309 hinv44 h64 as ⟨v1310, s45, hinv45, h_v1310⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 h_v1171 dropping h_v1172 h_v1309 he_v1310 hinv44 e_v1310 s44 v1172 v1309
        store_step with Store.apply_mk_rep s45 v1171 v1310 _ _ hinv45 h64 h_v1171 h_v1310 as ⟨v1311, s46, hinv46, h_v1311⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 h_v1157 dropping h_v1171 h_v1310 hinv45 s45 v1171 v1310
        store_step with Store.apply_mk_rep s46 v1157 v1311 _ _ hinv46 h64 h_v1157 h_v1311 as ⟨v1312, s47, hinv47, h_v1312⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1156 dropping h_v1157 h_v1311 hinv46 s46 v1157 v1311
        store_step with Store.apply_mk_rep s47 v1156 v1312 _ _ hinv47 h64 h_v1156 h_v1312 as ⟨v1313, s48, hinv48, h_v1313⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 dropping h_v1156 h_v1312 hinv47 s47 v1156 v1312
        step as ⟨e_v1314, he_v1314⟩
        store_step with CtorSpec.eo__2d.construct s48 e_v1314 (by rw [he_v1314]; exact empty_args) hinv48 h64 as ⟨v1314, s49, hinv49, h_v1314⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 dropping he_v1314 hinv48 e_v1314 s48
        step as ⟨e_v1315, he_v1315⟩
        store_step with CtorSpec.eo_str_2elen.construct s49 e_v1315 (by rw [he_v1315]; exact empty_args) hinv49 h64 as ⟨v1315, s50, hinv50, h_v1315⟩ growing hG carrying h_a0 h_v4 h_v7 h_v24 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping he_v1315 hinv49 e_v1315 s49
        store_step with Store.apply_rep s50 v1315 v24 _ _ hinv50 h64 h_v1315 h_v24 (by ns_tac) (by ns_tac) as ⟨v1316, s51, hinv51, h_v1316⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1314 dropping h_v1315 h_v24 hinv50 s50 v1315 v24
        store_step with Store.apply_rep s51 v1314 v1316 _ _ hinv51 h64 h_v1314 h_v1316 (by ns_tac) (by ns_tac) as ⟨v1317, s52, hinv52, h_v1317⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 dropping h_v1314 h_v1316 hinv51 s51 v1314 v1316
        step as ⟨e_v1318, he_v1318⟩
        store_step with CtorSpec.eo_str_2elen.construct s52 e_v1318 (by rw [he_v1318]; exact empty_args) hinv52 h64 as ⟨v1318, s53, hinv53, h_v1318⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 dropping he_v1318 hinv52 e_v1318 s52
        step as ⟨e_v1319, he_v1319⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s53 e_v1319 (by rw [he_v1319]; exact empty_args) hinv53 h64 as ⟨v1319, s54, hinv54, h_v1319⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping he_v1319 hinv53 e_v1319 s53
        step as ⟨e_v1320, he_v1320⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s54 e_v1320 (by rw [he_v1320]; exact empty_args) hinv54 h64 as ⟨v1320, s55, hinv55, h_v1320⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping he_v1320 hinv54 e_v1320 s54
        have h_ite_v1327 := (show if_137_eo__24eo_5fprog_5fconcat_5fcprop s55 a0 v4 ⦃ r s' => s'.Inv ∧ s55.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_137_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s55
          rcases Store.boolean_value_term h_a0 with ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩ | ⟨hx_1321, hbv_1321⟩
          · ite_branch hbv_1321
            step as ⟨e_v1321, he_v1321⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s55 e_v1321 (by rw [he_v1321]; exact empty_args) hinv55 h64 as ⟨v1321, s56, hinv56, h_v1321⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping he_v1321 e_v1321
            step as ⟨e_v1322, he_v1322⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s56 e_v1322 (by rw [he_v1322]; exact empty_args) hinv56 h64 as ⟨v1322, s57, hinv57, h_v1322⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1321 dropping he_v1322 e_v1322
            step as ⟨e_v1323, he_v1323⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s57 e_v1323 (by rw [he_v1323]; rfl) h_v1322 h_v4 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1323, s58, hinv58, h_v1323⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1321 dropping h_v1322 he_v1323 e_v1323 v1322
            step as ⟨e_v1324, he_v1324⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s58 e_v1324 (by rw [he_v1324]; rfl) h_v1321 h_v1323 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1324, s59, hinv59, h_v1324⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_v1321 h_v1323 he_v1324 e_v1324 v1321 v1323
            ite_done hinv59 hG with (eo_ite_true_rep _ hx_1321 h_v1324)
          · ite_branch hbv_1321
            step as ⟨e_v1325, he_v1325⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s55 e_v1325 (by rw [he_v1325]; exact empty_args) hinv55 h64 as ⟨v1325, s56, hinv56, h_v1325⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping he_v1325 e_v1325
            step as ⟨e_v1326, he_v1326⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s56 e_v1326 (by rw [he_v1326]; rfl) h_v1325 h_v4 hinv56 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1326, s57, hinv57, h_v1326⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_v1325 he_v1326 e_v1326 v1325
            ite_done hinv57 hG with (eo_ite_false_rep _ hx_1321 h_v1326)
          · ite_branch hbv_1321
            ite_stuck hinv55 hG with hx_1321)
        store_step with h_ite_v1327 as ⟨v1327, s56, hinv56, h_v1327⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 dropping h_ite_v1327 hinv55 s55
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s56 0#u32 (0) (by scalar_tac) hinv56 h64 as ⟨v1328, s57, hinv57, h_v1328⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 h_v1320 h_v1327 dropping hinv56 s56
        step as ⟨e_v1329, he_v1329⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s57 e_v1329 (by rw [he_v1329]; rfl) h_v1320 h_v1327 h_v1328 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1329, s58, hinv58, h_v1329⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1319 dropping h_v1320 h_v1327 h_v1328 he_v1329 hinv57 e_v1329 s57 v1320 v1327 v1328
        store_step with Store.apply_mk_rep s58 v1319 v1329 _ _ hinv58 h64 h_v1319 h_v1329 as ⟨v1330, s59, hinv59, h_v1330⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1319 h_v1329 hinv58 s58 v1319 v1329
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s59 0#u32 (0) (by scalar_tac) hinv59 h64 as ⟨v1331, s60, hinv60, h_v1331⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1330 dropping hinv59 s59
        store_step with Store.apply_mk_rep s60 v1330 v1331 _ _ hinv60 h64 h_v1330 h_v1331 as ⟨v1332, s61, hinv61, h_v1332⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1330 h_v1331 hinv60 s60 v1330 v1331
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s61 1#u32 (1) (by scalar_tac) hinv61 h64 as ⟨v1333, s62, hinv62, h_v1333⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 dropping hinv61 s61
        have h_ite_v1440 := (show if_150_eo__24eo_5fprog_5fconcat_5fcprop s62 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s62.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_150_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s62
          rcases Store.boolean_value_term h_a0 with ⟨hx_1334, hbv_1334⟩ | ⟨hx_1334, hbv_1334⟩ | ⟨hx_1334, hbv_1334⟩
          · ite_branch hbv_1334
            step as ⟨e_v1334, he_v1334⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s62 e_v1334 (by rw [he_v1334]; exact empty_args) hinv62 h64 as ⟨v1334, s63, hinv63, h_v1334⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping he_v1334 e_v1334
            step as ⟨e_v1335, he_v1335⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v1335 (by rw [he_v1335]; exact empty_args) hinv63 h64 as ⟨v1335, s64, hinv64, h_v1335⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 dropping he_v1335 e_v1335
            have h_ite_v1384 := (show if_143_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_143_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s64
              rcases Store.boolean_value_term h_a0 with ⟨hx_1336, hbv_1336⟩ | ⟨hx_1336, hbv_1336⟩ | ⟨hx_1336, hbv_1336⟩
              · ite_branch hbv_1336
                step as ⟨e_v1336, he_v1336⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1336 (by rw [he_v1336]; exact empty_args) hinv64 h64 as ⟨v1336, s65, hinv65, h_v1336⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping he_v1336 e_v1336
                have h_ite_v1343 := (show if_138_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v4 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_138_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s65
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1337, hbv_1337⟩ | ⟨hx_1337, hbv_1337⟩ | ⟨hx_1337, hbv_1337⟩
                  · ite_branch hbv_1337
                    step as ⟨e_v1337, he_v1337⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1337 (by rw [he_v1337]; exact empty_args) hinv65 h64 as ⟨v1337, s66, hinv66, h_v1337⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 dropping he_v1337 e_v1337
                    step as ⟨e_v1338, he_v1338⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s66 e_v1338 (by rw [he_v1338]; exact empty_args) hinv66 h64 as ⟨v1338, s67, hinv67, h_v1338⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 h_v1337 dropping he_v1338 e_v1338
                    step as ⟨e_v1339, he_v1339⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1339 (by rw [he_v1339]; rfl) h_v1338 h_v4 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1339, s68, hinv68, h_v1339⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 h_v1337 dropping h_v1338 he_v1339 e_v1339 v1338
                    step as ⟨e_v1340, he_v1340⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1340 (by rw [he_v1340]; rfl) h_v1337 h_v1339 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1340, s69, hinv69, h_v1340⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 dropping h_v1337 h_v1339 he_v1340 e_v1340 v1337 v1339
                    ite_done hinv69 hG with (eo_ite_true_rep _ hx_1337 h_v1340)
                  · ite_branch hbv_1337
                    step as ⟨e_v1341, he_v1341⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1341 (by rw [he_v1341]; exact empty_args) hinv65 h64 as ⟨v1341, s66, hinv66, h_v1341⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 dropping he_v1341 e_v1341
                    step as ⟨e_v1342, he_v1342⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1342 (by rw [he_v1342]; rfl) h_v1341 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1342, s67, hinv67, h_v1342⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 dropping h_v1341 he_v1342 e_v1342 v1341
                    ite_done hinv67 hG with (eo_ite_false_rep _ hx_1337 h_v1342)
                  · ite_branch hbv_1337
                    ite_stuck hinv65 hG with hx_1337)
                store_step with h_ite_v1343 as ⟨v1343, s66, hinv66, h_v1343⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 dropping h_ite_v1343
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by scalar_tac) hinv66 h64 as ⟨v1344, s67, hinv67, h_v1344⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1336 h_v1343 dropping
                step as ⟨e_v1345, he_v1345⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1345 (by rw [he_v1345]; rfl) h_v1336 h_v1343 h_v1344 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1345, s68, hinv68, h_v1345⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping h_v1336 h_v1343 h_v1344 he_v1345 e_v1345 v1336 v1343 v1344
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s68 0#u32 (0) (by scalar_tac) hinv68 h64 as ⟨v1346, s69, hinv69, h_v1346⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 dropping
                step as ⟨e_v1347, he_v1347⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1347 (by rw [he_v1347]; exact empty_args) hinv69 h64 as ⟨v1347, s70, hinv70, h_v1347⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 dropping he_v1347 e_v1347
                have h_ite_v1354 := (show if_139_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_139_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s70
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1348, hbv_1348⟩ | ⟨hx_1348, hbv_1348⟩ | ⟨hx_1348, hbv_1348⟩
                  · ite_branch hbv_1348
                    step as ⟨e_v1348, he_v1348⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1348 (by rw [he_v1348]; exact empty_args) hinv70 h64 as ⟨v1348, s71, hinv71, h_v1348⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping he_v1348 e_v1348
                    step as ⟨e_v1349, he_v1349⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v1349 (by rw [he_v1349]; exact empty_args) hinv71 h64 as ⟨v1349, s72, hinv72, h_v1349⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1348 dropping he_v1349 e_v1349
                    step as ⟨e_v1350, he_v1350⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v1350 (by rw [he_v1350]; rfl) h_v1349 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1350, s73, hinv73, h_v1350⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1348 dropping h_v1349 he_v1350 e_v1350 v1349
                    step as ⟨e_v1351, he_v1351⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1351 (by rw [he_v1351]; rfl) h_v1348 h_v1350 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1351, s74, hinv74, h_v1351⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_v1348 h_v1350 he_v1351 e_v1351 v1348 v1350
                    ite_done hinv74 hG with (eo_ite_true_rep _ hx_1348 h_v1351)
                  · ite_branch hbv_1348
                    step as ⟨e_v1352, he_v1352⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1352 (by rw [he_v1352]; exact empty_args) hinv70 h64 as ⟨v1352, s71, hinv71, h_v1352⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping he_v1352 e_v1352
                    step as ⟨e_v1353, he_v1353⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1353 (by rw [he_v1353]; rfl) h_v1352 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1353, s72, hinv72, h_v1353⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_v1352 he_v1353 e_v1353 v1352
                    ite_done hinv72 hG with (eo_ite_false_rep _ hx_1348 h_v1353)
                  · ite_branch hbv_1348
                    ite_stuck hinv70 hG with hx_1348)
                store_step with h_ite_v1354 as ⟨v1354, s71, hinv71, h_v1354⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 dropping h_ite_v1354
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by scalar_tac) hinv71 h64 as ⟨v1355, s72, hinv72, h_v1355⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1347 h_v1354 dropping
                step as ⟨e_v1356, he_v1356⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1356 (by rw [he_v1356]; rfl) h_v1347 h_v1354 h_v1355 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1356, s73, hinv73, h_v1356⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1347 h_v1354 h_v1355 he_v1356 e_v1356 v1347 v1354 v1355
                step as ⟨e_v1357, he_v1357⟩
                store_step with Store.builtin_spec_len s73 e_v1357 (by rw [he_v1357]; rfl) h_v1356 hinv73 h64 as ⟨v1357, s74, hinv74, h_v1357⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1356 he_v1357 e_v1357 v1356
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s74 2#u32 (-2) (by scalar_tac) hinv74 h64 as ⟨v1358, s75, hinv75, h_v1358⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 h_v1357 dropping
                step as ⟨e_v1359, he_v1359⟩
                store_step with Store.builtin_spec_add s75 e_v1359 (by rw [he_v1359]; rfl) h_v1357 h_v1358 hinv75 h64 as ⟨v1359, s76, hinv76, h_v1359⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1345 h_v1346 dropping h_v1357 h_v1358 he_v1359 e_v1359 v1357 v1358
                step as ⟨e_v1360, he_v1360⟩
                store_step with Store.builtin_spec_extract s76 e_v1360 (by rw [he_v1360]; rfl) h_v1345 h_v1346 h_v1359 hinv76 h64 as ⟨v1360, s77, hinv77, h_v1360⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping h_v1345 h_v1346 h_v1359 he_v1360 e_v1360 v1345 v1346 v1359
                ite_done hinv77 hG with (eo_ite_true_rep _ hx_1336 h_v1360)
              · ite_branch hbv_1336
                step as ⟨e_v1361, he_v1361⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1361 (by rw [he_v1361]; exact empty_args) hinv64 h64 as ⟨v1361, s65, hinv65, h_v1361⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping he_v1361 e_v1361
                have h_ite_v1368 := (show if_140_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v4 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_140_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s65
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1362, hbv_1362⟩ | ⟨hx_1362, hbv_1362⟩ | ⟨hx_1362, hbv_1362⟩
                  · ite_branch hbv_1362
                    step as ⟨e_v1362, he_v1362⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1362 (by rw [he_v1362]; exact empty_args) hinv65 h64 as ⟨v1362, s66, hinv66, h_v1362⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 dropping he_v1362 e_v1362
                    step as ⟨e_v1363, he_v1363⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s66 e_v1363 (by rw [he_v1363]; exact empty_args) hinv66 h64 as ⟨v1363, s67, hinv67, h_v1363⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 h_v1362 dropping he_v1363 e_v1363
                    step as ⟨e_v1364, he_v1364⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1364 (by rw [he_v1364]; rfl) h_v1363 h_v4 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1364, s68, hinv68, h_v1364⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 h_v1362 dropping h_v1363 he_v1364 e_v1364 v1363
                    step as ⟨e_v1365, he_v1365⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1365 (by rw [he_v1365]; rfl) h_v1362 h_v1364 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1365, s69, hinv69, h_v1365⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 dropping h_v1362 h_v1364 he_v1365 e_v1365 v1362 v1364
                    ite_done hinv69 hG with (eo_ite_true_rep _ hx_1362 h_v1365)
                  · ite_branch hbv_1362
                    step as ⟨e_v1366, he_v1366⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1366 (by rw [he_v1366]; exact empty_args) hinv65 h64 as ⟨v1366, s66, hinv66, h_v1366⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 dropping he_v1366 e_v1366
                    step as ⟨e_v1367, he_v1367⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1367 (by rw [he_v1367]; rfl) h_v1366 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1367, s67, hinv67, h_v1367⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 dropping h_v1366 he_v1367 e_v1367 v1366
                    ite_done hinv67 hG with (eo_ite_false_rep _ hx_1362 h_v1367)
                  · ite_branch hbv_1362
                    ite_stuck hinv65 hG with hx_1362)
                store_step with h_ite_v1368 as ⟨v1368, s66, hinv66, h_v1368⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 dropping h_ite_v1368
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s66 0#u32 (0) (by scalar_tac) hinv66 h64 as ⟨v1369, s67, hinv67, h_v1369⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1361 h_v1368 dropping
                step as ⟨e_v1370, he_v1370⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1370 (by rw [he_v1370]; rfl) h_v1361 h_v1368 h_v1369 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1370, s68, hinv68, h_v1370⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping h_v1361 h_v1368 h_v1369 he_v1370 e_v1370 v1361 v1368 v1369
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s68 1#u32 (1) (by scalar_tac) hinv68 h64 as ⟨v1371, s69, hinv69, h_v1371⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 dropping
                step as ⟨e_v1372, he_v1372⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1372 (by rw [he_v1372]; exact empty_args) hinv69 h64 as ⟨v1372, s70, hinv70, h_v1372⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 dropping he_v1372 e_v1372
                have h_ite_v1379 := (show if_141_eo__24eo_5fprog_5fconcat_5fcprop s70 a0 v4 ⦃ r s' => s'.Inv ∧ s70.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_141_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s70
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1373, hbv_1373⟩ | ⟨hx_1373, hbv_1373⟩ | ⟨hx_1373, hbv_1373⟩
                  · ite_branch hbv_1373
                    step as ⟨e_v1373, he_v1373⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1373 (by rw [he_v1373]; exact empty_args) hinv70 h64 as ⟨v1373, s71, hinv71, h_v1373⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping he_v1373 e_v1373
                    step as ⟨e_v1374, he_v1374⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s71 e_v1374 (by rw [he_v1374]; exact empty_args) hinv71 h64 as ⟨v1374, s72, hinv72, h_v1374⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1373 dropping he_v1374 e_v1374
                    step as ⟨e_v1375, he_v1375⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s72 e_v1375 (by rw [he_v1375]; rfl) h_v1374 h_v4 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1375, s73, hinv73, h_v1375⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1373 dropping h_v1374 he_v1375 e_v1375 v1374
                    step as ⟨e_v1376, he_v1376⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1376 (by rw [he_v1376]; rfl) h_v1373 h_v1375 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1376, s74, hinv74, h_v1376⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_v1373 h_v1375 he_v1376 e_v1376 v1373 v1375
                    ite_done hinv74 hG with (eo_ite_true_rep _ hx_1373 h_v1376)
                  · ite_branch hbv_1373
                    step as ⟨e_v1377, he_v1377⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1377 (by rw [he_v1377]; exact empty_args) hinv70 h64 as ⟨v1377, s71, hinv71, h_v1377⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping he_v1377 e_v1377
                    step as ⟨e_v1378, he_v1378⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1378 (by rw [he_v1378]; rfl) h_v1377 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1378, s72, hinv72, h_v1378⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_v1377 he_v1378 e_v1378 v1377
                    ite_done hinv72 hG with (eo_ite_false_rep _ hx_1373 h_v1378)
                  · ite_branch hbv_1373
                    ite_stuck hinv70 hG with hx_1373)
                store_step with h_ite_v1379 as ⟨v1379, s71, hinv71, h_v1379⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 dropping h_ite_v1379
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s71 0#u32 (0) (by scalar_tac) hinv71 h64 as ⟨v1380, s72, hinv72, h_v1380⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 h_v1372 h_v1379 dropping
                step as ⟨e_v1381, he_v1381⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1381 (by rw [he_v1381]; rfl) h_v1372 h_v1379 h_v1380 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1381, s73, hinv73, h_v1381⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 dropping h_v1372 h_v1379 h_v1380 he_v1381 e_v1381 v1372 v1379 v1380
                step as ⟨e_v1382, he_v1382⟩
                store_step with Store.builtin_spec_len s73 e_v1382 (by rw [he_v1382]; rfl) h_v1381 hinv73 h64 as ⟨v1382, s74, hinv74, h_v1382⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 h_v1370 h_v1371 dropping h_v1381 he_v1382 e_v1382 v1381
                step as ⟨e_v1383, he_v1383⟩
                store_step with Store.builtin_spec_extract s74 e_v1383 (by rw [he_v1383]; rfl) h_v1370 h_v1371 h_v1382 hinv74 h64 as ⟨v1383, s75, hinv75, h_v1383⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping h_v1370 h_v1371 h_v1382 he_v1383 e_v1383 v1370 v1371 v1382
                ite_done hinv75 hG with (eo_ite_false_rep _ hx_1336 h_v1383)
              · ite_branch hbv_1336
                ite_stuck hinv64 hG with hx_1336)
            store_step with h_ite_v1384 as ⟨v1384, s65, hinv65, h_v1384⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 h_v1335 dropping h_ite_v1384
            step as ⟨e_v1385, he_v1385⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1385 (by rw [he_v1385]; rfl) h_v1335 h_v1384 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1385, s66, hinv66, h_v1385⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 dropping h_v1335 h_v1384 he_v1385 e_v1385 v1335 v1384
            store_step with ih.eo__24str_5fflatten s66 v1385 _ hinv66 h64 (hG.rem hrem) h_v1385 as ⟨v1386, s67, hinv67, h_v1386⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1334 dropping h_v1385 v1385
            step as ⟨e_v1387, he_v1387⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1387 (by rw [he_v1387]; rfl) h_v1334 h_v1386 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1387, s68, hinv68, h_v1387⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_v1334 h_v1386 he_v1387 e_v1387 v1334 v1386
            ite_done hinv68 hG with (eo_ite_true_rep _ hx_1334 h_v1387)
          · ite_branch hbv_1334
            step as ⟨e_v1388, he_v1388⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s62 e_v1388 (by rw [he_v1388]; exact empty_args) hinv62 h64 as ⟨v1388, s63, hinv63, h_v1388⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping he_v1388 e_v1388
            have h_ite_v1437 := (show if_149_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_149_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s63
              rcases Store.boolean_value_term h_a0 with ⟨hx_1389, hbv_1389⟩ | ⟨hx_1389, hbv_1389⟩ | ⟨hx_1389, hbv_1389⟩
              · ite_branch hbv_1389
                step as ⟨e_v1389, he_v1389⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v1389 (by rw [he_v1389]; exact empty_args) hinv63 h64 as ⟨v1389, s64, hinv64, h_v1389⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping he_v1389 e_v1389
                have h_ite_v1396 := (show if_144_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_144_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s64
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1390, hbv_1390⟩ | ⟨hx_1390, hbv_1390⟩ | ⟨hx_1390, hbv_1390⟩
                  · ite_branch hbv_1390
                    step as ⟨e_v1390, he_v1390⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1390 (by rw [he_v1390]; exact empty_args) hinv64 h64 as ⟨v1390, s65, hinv65, h_v1390⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 dropping he_v1390 e_v1390
                    step as ⟨e_v1391, he_v1391⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1391 (by rw [he_v1391]; exact empty_args) hinv65 h64 as ⟨v1391, s66, hinv66, h_v1391⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 h_v1390 dropping he_v1391 e_v1391
                    step as ⟨e_v1392, he_v1392⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1392 (by rw [he_v1392]; rfl) h_v1391 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1392, s67, hinv67, h_v1392⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 h_v1390 dropping h_v1391 he_v1392 e_v1392 v1391
                    step as ⟨e_v1393, he_v1393⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1393 (by rw [he_v1393]; rfl) h_v1390 h_v1392 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1393, s68, hinv68, h_v1393⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 dropping h_v1390 h_v1392 he_v1393 e_v1393 v1390 v1392
                    ite_done hinv68 hG with (eo_ite_true_rep _ hx_1390 h_v1393)
                  · ite_branch hbv_1390
                    step as ⟨e_v1394, he_v1394⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1394 (by rw [he_v1394]; exact empty_args) hinv64 h64 as ⟨v1394, s65, hinv65, h_v1394⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 dropping he_v1394 e_v1394
                    step as ⟨e_v1395, he_v1395⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1395 (by rw [he_v1395]; rfl) h_v1394 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1395, s66, hinv66, h_v1395⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 dropping h_v1394 he_v1395 e_v1395 v1394
                    ite_done hinv66 hG with (eo_ite_false_rep _ hx_1390 h_v1395)
                  · ite_branch hbv_1390
                    ite_stuck hinv64 hG with hx_1390)
                store_step with h_ite_v1396 as ⟨v1396, s65, hinv65, h_v1396⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 dropping h_ite_v1396
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v1397, s66, hinv66, h_v1397⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1389 h_v1396 dropping
                step as ⟨e_v1398, he_v1398⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1398 (by rw [he_v1398]; rfl) h_v1389 h_v1396 h_v1397 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1398, s67, hinv67, h_v1398⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping h_v1389 h_v1396 h_v1397 he_v1398 e_v1398 v1389 v1396 v1397
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s67 0#u32 (0) (by scalar_tac) hinv67 h64 as ⟨v1399, s68, hinv68, h_v1399⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 dropping
                step as ⟨e_v1400, he_v1400⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s68 e_v1400 (by rw [he_v1400]; exact empty_args) hinv68 h64 as ⟨v1400, s69, hinv69, h_v1400⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 dropping he_v1400 e_v1400
                have h_ite_v1407 := (show if_145_eo__24eo_5fprog_5fconcat_5fcprop s69 a0 v4 ⦃ r s' => s'.Inv ∧ s69.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_145_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s69
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1401, hbv_1401⟩ | ⟨hx_1401, hbv_1401⟩ | ⟨hx_1401, hbv_1401⟩
                  · ite_branch hbv_1401
                    step as ⟨e_v1401, he_v1401⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1401 (by rw [he_v1401]; exact empty_args) hinv69 h64 as ⟨v1401, s70, hinv70, h_v1401⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 dropping he_v1401 e_v1401
                    step as ⟨e_v1402, he_v1402⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1402 (by rw [he_v1402]; exact empty_args) hinv70 h64 as ⟨v1402, s71, hinv71, h_v1402⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 h_v1401 dropping he_v1402 e_v1402
                    step as ⟨e_v1403, he_v1403⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1403 (by rw [he_v1403]; rfl) h_v1402 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1403, s72, hinv72, h_v1403⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 h_v1401 dropping h_v1402 he_v1403 e_v1403 v1402
                    step as ⟨e_v1404, he_v1404⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1404 (by rw [he_v1404]; rfl) h_v1401 h_v1403 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1404, s73, hinv73, h_v1404⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_v1401 h_v1403 he_v1404 e_v1404 v1401 v1403
                    ite_done hinv73 hG with (eo_ite_true_rep _ hx_1401 h_v1404)
                  · ite_branch hbv_1401
                    step as ⟨e_v1405, he_v1405⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1405 (by rw [he_v1405]; exact empty_args) hinv69 h64 as ⟨v1405, s70, hinv70, h_v1405⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 dropping he_v1405 e_v1405
                    step as ⟨e_v1406, he_v1406⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v1406 (by rw [he_v1406]; rfl) h_v1405 h_v4 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1406, s71, hinv71, h_v1406⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_v1405 he_v1406 e_v1406 v1405
                    ite_done hinv71 hG with (eo_ite_false_rep _ hx_1401 h_v1406)
                  · ite_branch hbv_1401
                    ite_stuck hinv69 hG with hx_1401)
                store_step with h_ite_v1407 as ⟨v1407, s70, hinv70, h_v1407⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 dropping h_ite_v1407
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by scalar_tac) hinv70 h64 as ⟨v1408, s71, hinv71, h_v1408⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1400 h_v1407 dropping
                step as ⟨e_v1409, he_v1409⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1409 (by rw [he_v1409]; rfl) h_v1400 h_v1407 h_v1408 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1409, s72, hinv72, h_v1409⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 dropping h_v1400 h_v1407 h_v1408 he_v1409 e_v1409 v1400 v1407 v1408
                step as ⟨e_v1410, he_v1410⟩
                store_step with Store.builtin_spec_len s72 e_v1410 (by rw [he_v1410]; rfl) h_v1409 hinv72 h64 as ⟨v1410, s73, hinv73, h_v1410⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 dropping h_v1409 he_v1410 e_v1410 v1409
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s73 2#u32 (-2) (by scalar_tac) hinv73 h64 as ⟨v1411, s74, hinv74, h_v1411⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 h_v1410 dropping
                step as ⟨e_v1412, he_v1412⟩
                store_step with Store.builtin_spec_add s74 e_v1412 (by rw [he_v1412]; rfl) h_v1410 h_v1411 hinv74 h64 as ⟨v1412, s75, hinv75, h_v1412⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1398 h_v1399 dropping h_v1410 h_v1411 he_v1412 e_v1412 v1410 v1411
                step as ⟨e_v1413, he_v1413⟩
                store_step with Store.builtin_spec_extract s75 e_v1413 (by rw [he_v1413]; rfl) h_v1398 h_v1399 h_v1412 hinv75 h64 as ⟨v1413, s76, hinv76, h_v1413⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping h_v1398 h_v1399 h_v1412 he_v1413 e_v1413 v1398 v1399 v1412
                ite_done hinv76 hG with (eo_ite_true_rep _ hx_1389 h_v1413)
              · ite_branch hbv_1389
                step as ⟨e_v1414, he_v1414⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v1414 (by rw [he_v1414]; exact empty_args) hinv63 h64 as ⟨v1414, s64, hinv64, h_v1414⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping he_v1414 e_v1414
                have h_ite_v1421 := (show if_146_eo__24eo_5fprog_5fconcat_5fcprop s64 a0 v4 ⦃ r s' => s'.Inv ∧ s64.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_146_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s64
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩
                  · ite_branch hbv_1415
                    step as ⟨e_v1415, he_v1415⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1415 (by rw [he_v1415]; exact empty_args) hinv64 h64 as ⟨v1415, s65, hinv65, h_v1415⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 dropping he_v1415 e_v1415
                    step as ⟨e_v1416, he_v1416⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1416 (by rw [he_v1416]; exact empty_args) hinv65 h64 as ⟨v1416, s66, hinv66, h_v1416⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 h_v1415 dropping he_v1416 e_v1416
                    step as ⟨e_v1417, he_v1417⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1417 (by rw [he_v1417]; rfl) h_v1416 h_v4 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1417, s67, hinv67, h_v1417⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 h_v1415 dropping h_v1416 he_v1417 e_v1417 v1416
                    step as ⟨e_v1418, he_v1418⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1418 (by rw [he_v1418]; rfl) h_v1415 h_v1417 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1418, s68, hinv68, h_v1418⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 dropping h_v1415 h_v1417 he_v1418 e_v1418 v1415 v1417
                    ite_done hinv68 hG with (eo_ite_true_rep _ hx_1415 h_v1418)
                  · ite_branch hbv_1415
                    step as ⟨e_v1419, he_v1419⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1419 (by rw [he_v1419]; exact empty_args) hinv64 h64 as ⟨v1419, s65, hinv65, h_v1419⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 dropping he_v1419 e_v1419
                    step as ⟨e_v1420, he_v1420⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s65 e_v1420 (by rw [he_v1420]; rfl) h_v1419 h_v4 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1420, s66, hinv66, h_v1420⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 dropping h_v1419 he_v1420 e_v1420 v1419
                    ite_done hinv66 hG with (eo_ite_false_rep _ hx_1415 h_v1420)
                  · ite_branch hbv_1415
                    ite_stuck hinv64 hG with hx_1415)
                store_step with h_ite_v1421 as ⟨v1421, s65, hinv65, h_v1421⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 dropping h_ite_v1421
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s65 0#u32 (0) (by scalar_tac) hinv65 h64 as ⟨v1422, s66, hinv66, h_v1422⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1414 h_v1421 dropping
                step as ⟨e_v1423, he_v1423⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s66 e_v1423 (by rw [he_v1423]; rfl) h_v1414 h_v1421 h_v1422 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1423, s67, hinv67, h_v1423⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping h_v1414 h_v1421 h_v1422 he_v1423 e_v1423 v1414 v1421 v1422
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by scalar_tac) hinv67 h64 as ⟨v1424, s68, hinv68, h_v1424⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 dropping
                step as ⟨e_v1425, he_v1425⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s68 e_v1425 (by rw [he_v1425]; exact empty_args) hinv68 h64 as ⟨v1425, s69, hinv69, h_v1425⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 dropping he_v1425 e_v1425
                have h_ite_v1432 := (show if_147_eo__24eo_5fprog_5fconcat_5fcprop s69 a0 v4 ⦃ r s' => s'.Inv ∧ s69.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_147_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s69
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1426, hbv_1426⟩ | ⟨hx_1426, hbv_1426⟩ | ⟨hx_1426, hbv_1426⟩
                  · ite_branch hbv_1426
                    step as ⟨e_v1426, he_v1426⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1426 (by rw [he_v1426]; exact empty_args) hinv69 h64 as ⟨v1426, s70, hinv70, h_v1426⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 dropping he_v1426 e_v1426
                    step as ⟨e_v1427, he_v1427⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1427 (by rw [he_v1427]; exact empty_args) hinv70 h64 as ⟨v1427, s71, hinv71, h_v1427⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 h_v1426 dropping he_v1427 e_v1427
                    step as ⟨e_v1428, he_v1428⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1428 (by rw [he_v1428]; rfl) h_v1427 h_v4 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1428, s72, hinv72, h_v1428⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 h_v1426 dropping h_v1427 he_v1428 e_v1428 v1427
                    step as ⟨e_v1429, he_v1429⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v1429 (by rw [he_v1429]; rfl) h_v1426 h_v1428 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1429, s73, hinv73, h_v1429⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_v1426 h_v1428 he_v1429 e_v1429 v1426 v1428
                    ite_done hinv73 hG with (eo_ite_true_rep _ hx_1426 h_v1429)
                  · ite_branch hbv_1426
                    step as ⟨e_v1430, he_v1430⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1430 (by rw [he_v1430]; exact empty_args) hinv69 h64 as ⟨v1430, s70, hinv70, h_v1430⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 dropping he_v1430 e_v1430
                    step as ⟨e_v1431, he_v1431⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v1431 (by rw [he_v1431]; rfl) h_v1430 h_v4 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1431, s71, hinv71, h_v1431⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_v1430 he_v1431 e_v1431 v1430
                    ite_done hinv71 hG with (eo_ite_false_rep _ hx_1426 h_v1431)
                  · ite_branch hbv_1426
                    ite_stuck hinv69 hG with hx_1426)
                store_step with h_ite_v1432 as ⟨v1432, s70, hinv70, h_v1432⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 dropping h_ite_v1432
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by scalar_tac) hinv70 h64 as ⟨v1433, s71, hinv71, h_v1433⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 h_v1425 h_v1432 dropping
                step as ⟨e_v1434, he_v1434⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1434 (by rw [he_v1434]; rfl) h_v1425 h_v1432 h_v1433 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1434, s72, hinv72, h_v1434⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 dropping h_v1425 h_v1432 h_v1433 he_v1434 e_v1434 v1425 v1432 v1433
                step as ⟨e_v1435, he_v1435⟩
                store_step with Store.builtin_spec_len s72 e_v1435 (by rw [he_v1435]; rfl) h_v1434 hinv72 h64 as ⟨v1435, s73, hinv73, h_v1435⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 h_v1423 h_v1424 dropping h_v1434 he_v1435 e_v1435 v1434
                step as ⟨e_v1436, he_v1436⟩
                store_step with Store.builtin_spec_extract s73 e_v1436 (by rw [he_v1436]; rfl) h_v1423 h_v1424 h_v1435 hinv73 h64 as ⟨v1436, s74, hinv74, h_v1436⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping h_v1423 h_v1424 h_v1435 he_v1436 e_v1436 v1423 v1424 v1435
                ite_done hinv74 hG with (eo_ite_false_rep _ hx_1389 h_v1436)
              · ite_branch hbv_1389
                ite_stuck hinv63 hG with hx_1389)
            store_step with h_ite_v1437 as ⟨v1437, s64, hinv64, h_v1437⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1388 dropping h_ite_v1437
            step as ⟨e_v1438, he_v1438⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s64 e_v1438 (by rw [he_v1438]; rfl) h_v1388 h_v1437 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1438, s65, hinv65, h_v1438⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_v1388 h_v1437 he_v1438 e_v1438 v1388 v1437
            store_step with ih.eo__24str_5fflatten s65 v1438 _ hinv65 h64 (hG.rem hrem) h_v1438 as ⟨v1439, s66, hinv66, h_v1439⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_v1438 v1438
            ite_done hinv66 hG with (eo_ite_false_rep _ hx_1334 h_v1439)
          · ite_branch hbv_1334
            ite_stuck hinv62 hG with hx_1334)
        store_step with h_ite_v1440 as ⟨v1440, s63, hinv63, h_v1440⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_ite_v1440 hinv62 s62
        have h_ite_v1469 := (show if_153_eo__24eo_5fprog_5fconcat_5fcprop s63 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s63.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_153_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s63
          rcases Store.boolean_value_term h_a0 with ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩ | ⟨hx_1441, hbv_1441⟩
          · ite_branch hbv_1441
            step as ⟨e_v1441, he_v1441⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v1441 (by rw [he_v1441]; exact empty_args) hinv63 h64 as ⟨v1441, s64, hinv64, h_v1441⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping he_v1441 e_v1441
            step as ⟨e_v1442, he_v1442⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1442 (by rw [he_v1442]; exact empty_args) hinv64 h64 as ⟨v1442, s65, hinv65, h_v1442⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping he_v1442 e_v1442
            step as ⟨e_v1443, he_v1443⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1443 (by rw [he_v1443]; exact empty_args) hinv65 h64 as ⟨v1443, s66, hinv66, h_v1443⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 dropping he_v1443 e_v1443
            have h_ite_v1450 := (show if_151_eo__24eo_5fprog_5fconcat_5fcprop s66 a0 v7 ⦃ r s' => s'.Inv ∧ s66.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_151_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s66
              rcases Store.boolean_value_term h_a0 with ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩ | ⟨hx_1444, hbv_1444⟩
              · ite_branch hbv_1444
                step as ⟨e_v1444, he_v1444⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s66 e_v1444 (by rw [he_v1444]; exact empty_args) hinv66 h64 as ⟨v1444, s67, hinv67, h_v1444⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping he_v1444 e_v1444
                step as ⟨e_v1445, he_v1445⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s67 e_v1445 (by rw [he_v1445]; exact empty_args) hinv67 h64 as ⟨v1445, s68, hinv68, h_v1445⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1444 dropping he_v1445 e_v1445
                step as ⟨e_v1446, he_v1446⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1446 (by rw [he_v1446]; rfl) h_v1445 h_v7 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1446, s69, hinv69, h_v1446⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1444 dropping h_v1445 he_v1446 e_v1446 v1445
                step as ⟨e_v1447, he_v1447⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s69 e_v1447 (by rw [he_v1447]; rfl) h_v1444 h_v1446 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1447, s70, hinv70, h_v1447⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_v1444 h_v1446 he_v1447 e_v1447 v1444 v1446
                ite_done hinv70 hG with (eo_ite_true_rep _ hx_1444 h_v1447)
              · ite_branch hbv_1444
                step as ⟨e_v1448, he_v1448⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s66 e_v1448 (by rw [he_v1448]; exact empty_args) hinv66 h64 as ⟨v1448, s67, hinv67, h_v1448⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping he_v1448 e_v1448
                step as ⟨e_v1449, he_v1449⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1449 (by rw [he_v1449]; rfl) h_v1448 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1449, s68, hinv68, h_v1449⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_v1448 he_v1449 e_v1449 v1448
                ite_done hinv68 hG with (eo_ite_false_rep _ hx_1444 h_v1449)
              · ite_branch hbv_1444
                ite_stuck hinv66 hG with hx_1444)
            store_step with h_ite_v1450 as ⟨v1450, s67, hinv67, h_v1450⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 dropping h_ite_v1450
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s67 1#u32 (1) (by scalar_tac) hinv67 h64 as ⟨v1451, s68, hinv68, h_v1451⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 h_v1443 h_v1450 dropping
            step as ⟨e_v1452, he_v1452⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1452 (by rw [he_v1452]; rfl) h_v1443 h_v1450 h_v1451 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1452, s69, hinv69, h_v1452⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 h_v1442 dropping h_v1443 h_v1450 h_v1451 he_v1452 e_v1452 v1443 v1450 v1451
            step as ⟨e_v1453, he_v1453⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s69 e_v1453 (by rw [he_v1453]; rfl) h_v1442 h_v1452 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1453, s70, hinv70, h_v1453⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping h_v1442 h_v1452 he_v1453 e_v1453 v1442 v1452
            store_step with ih.eo__24str_5fflatten s70 v1453 _ hinv70 h64 (hG.rem hrem) h_v1453 as ⟨v1454, s71, hinv71, h_v1454⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1441 dropping h_v1453 v1453
            step as ⟨e_v1455, he_v1455⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s71 e_v1455 (by rw [he_v1455]; rfl) h_v1441 h_v1454 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1455, s72, hinv72, h_v1455⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1441 h_v1454 he_v1455 e_v1455 v1441 v1454
            ite_done hinv72 hG with (eo_ite_true_rep _ hx_1441 h_v1455)
          · ite_branch hbv_1441
            step as ⟨e_v1456, he_v1456⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s63 e_v1456 (by rw [he_v1456]; exact empty_args) hinv63 h64 as ⟨v1456, s64, hinv64, h_v1456⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping he_v1456 e_v1456
            step as ⟨e_v1457, he_v1457⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s64 e_v1457 (by rw [he_v1457]; exact empty_args) hinv64 h64 as ⟨v1457, s65, hinv65, h_v1457⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 dropping he_v1457 e_v1457
            have h_ite_v1464 := (show if_152_eo__24eo_5fprog_5fconcat_5fcprop s65 a0 v7 ⦃ r s' => s'.Inv ∧ s65.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_152_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s65
              rcases Store.boolean_value_term h_a0 with ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩ | ⟨hx_1458, hbv_1458⟩
              · ite_branch hbv_1458
                step as ⟨e_v1458, he_v1458⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1458 (by rw [he_v1458]; exact empty_args) hinv65 h64 as ⟨v1458, s66, hinv66, h_v1458⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping he_v1458 e_v1458
                step as ⟨e_v1459, he_v1459⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s66 e_v1459 (by rw [he_v1459]; exact empty_args) hinv66 h64 as ⟨v1459, s67, hinv67, h_v1459⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1458 dropping he_v1459 e_v1459
                step as ⟨e_v1460, he_v1460⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s67 e_v1460 (by rw [he_v1460]; rfl) h_v1459 h_v7 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1460, s68, hinv68, h_v1460⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1458 dropping h_v1459 he_v1460 e_v1460 v1459
                step as ⟨e_v1461, he_v1461⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s68 e_v1461 (by rw [he_v1461]; rfl) h_v1458 h_v1460 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1461, s69, hinv69, h_v1461⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_v1458 h_v1460 he_v1461 e_v1461 v1458 v1460
                ite_done hinv69 hG with (eo_ite_true_rep _ hx_1458 h_v1461)
              · ite_branch hbv_1458
                step as ⟨e_v1462, he_v1462⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s65 e_v1462 (by rw [he_v1462]; exact empty_args) hinv65 h64 as ⟨v1462, s66, hinv66, h_v1462⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping he_v1462 e_v1462
                step as ⟨e_v1463, he_v1463⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s66 e_v1463 (by rw [he_v1463]; rfl) h_v1462 h_v7 hinv66 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1463, s67, hinv67, h_v1463⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_v1462 he_v1463 e_v1463 v1462
                ite_done hinv67 hG with (eo_ite_false_rep _ hx_1458 h_v1463)
              · ite_branch hbv_1458
                ite_stuck hinv65 hG with hx_1458)
            store_step with h_ite_v1464 as ⟨v1464, s66, hinv66, h_v1464⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 dropping h_ite_v1464
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s66 1#u32 (1) (by scalar_tac) hinv66 h64 as ⟨v1465, s67, hinv67, h_v1465⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 h_v1457 h_v1464 dropping
            step as ⟨e_v1466, he_v1466⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s67 e_v1466 (by rw [he_v1466]; rfl) h_v1457 h_v1464 h_v1465 hinv67 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1466, s68, hinv68, h_v1466⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 h_v1456 dropping h_v1457 h_v1464 h_v1465 he_v1466 e_v1466 v1457 v1464 v1465
            step as ⟨e_v1467, he_v1467⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s68 e_v1467 (by rw [he_v1467]; rfl) h_v1456 h_v1466 hinv68 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1467, s69, hinv69, h_v1467⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1456 h_v1466 he_v1467 e_v1467 v1456 v1466
            store_step with ih.eo__24str_5fflatten s69 v1467 _ hinv69 h64 (hG.rem hrem) h_v1467 as ⟨v1468, s70, hinv70, h_v1468⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_v1467 v1467
            ite_done hinv70 hG with (eo_ite_false_rep _ hx_1441 h_v1468)
          · ite_branch hbv_1441
            ite_stuck hinv63 hG with hx_1441)
        store_step with h_ite_v1469 as ⟨v1469, s64, hinv64, h_v1469⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 h_v1440 dropping h_ite_v1469 hinv63 s63
        store_step with ih.eo__24str_5foverlap_5frec s64 v1440 v1469 _ _ hinv64 h64 (hG.rem hrem) h_v1440 h_v1469 as ⟨v1470, s65, hinv65, h_v1470⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 h_v1333 dropping h_v1440 h_v1469 hinv64 s64 v1440 v1469
        step as ⟨e_v1471, he_v1471⟩
        store_step with Store.builtin_spec_add s65 e_v1471 (by rw [he_v1471]; rfl) h_v1333 h_v1470 hinv65 h64 as ⟨v1471, s66, hinv66, h_v1471⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 h_v1332 dropping h_v1333 h_v1470 he_v1471 hinv65 e_v1471 s65 v1333 v1470
        store_step with Store.apply_mk_rep s66 v1332 v1471 _ _ hinv66 h64 h_v1332 h_v1471 as ⟨v1472, s67, hinv67, h_v1472⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 h_v1318 dropping h_v1332 h_v1471 hinv66 s66 v1332 v1471
        store_step with Store.apply_mk_rep s67 v1318 v1472 _ _ hinv67 h64 h_v1318 h_v1472 as ⟨v1473, s68, hinv68, h_v1473⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 h_v1317 dropping h_v1318 h_v1472 hinv67 s67 v1318 v1472
        store_step with Store.apply_mk_rep s68 v1317 v1473 _ _ hinv68 h64 h_v1317 h_v1473 as ⟨v1474, s69, hinv69, h_v1474⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 h_v1313 dropping h_v1317 h_v1473 hinv68 s68 v1317 v1473
        store_step with Store.apply_mk_rep s69 v1313 v1474 _ _ hinv69 h64 h_v1313 h_v1474 as ⟨v1475, s70, hinv70, h_v1475⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 h_v1154 dropping h_v1313 h_v1474 hinv69 s69 v1313 v1474
        store_step with Store.apply_mk_rep s70 v1154 v1475 _ _ hinv70 h64 h_v1154 h_v1475 as ⟨v1476, s71, hinv71, h_v1476⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1153 dropping h_v1154 h_v1475 hinv70 s70 v1154 v1475
        store_step with Store.apply_mk_rep s71 v1153 v1476 _ _ hinv71 h64 h_v1153 h_v1476 as ⟨v1477, s72, hinv72, h_v1477⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 dropping h_v1153 h_v1476 hinv71 s71 v1153 v1476
        step as ⟨e_v1478, he_v1478⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v1478 (by rw [he_v1478]; exact empty_args) hinv72 h64 as ⟨v1478, s73, hinv73, h_v1478⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 dropping he_v1478 hinv72 e_v1478 s72
        step as ⟨e_v1479, he_v1479⟩
        store_step with CtorSpec.eo_str_2esubstr.construct s73 e_v1479 (by rw [he_v1479]; exact empty_args) hinv73 h64 as ⟨v1479, s74, hinv74, h_v1479⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 dropping he_v1479 hinv73 e_v1479 s73
        step as ⟨e_v1480, he_v1480⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v1480 (by rw [he_v1480]; exact empty_args) hinv74 h64 as ⟨v1480, s75, hinv75, h_v1480⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 dropping he_v1480 hinv74 e_v1480 s74
        have h_ite_v1487 := (show if_154_eo__24eo_5fprog_5fconcat_5fcprop s75 a0 v4 ⦃ r s' => s'.Inv ∧ s75.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_154_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s75
          rcases Store.boolean_value_term h_a0 with ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩ | ⟨hx_1481, hbv_1481⟩
          · ite_branch hbv_1481
            step as ⟨e_v1481, he_v1481⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s75 e_v1481 (by rw [he_v1481]; exact empty_args) hinv75 h64 as ⟨v1481, s76, hinv76, h_v1481⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping he_v1481 e_v1481
            step as ⟨e_v1482, he_v1482⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s76 e_v1482 (by rw [he_v1482]; exact empty_args) hinv76 h64 as ⟨v1482, s77, hinv77, h_v1482⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1481 dropping he_v1482 e_v1482
            step as ⟨e_v1483, he_v1483⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s77 e_v1483 (by rw [he_v1483]; rfl) h_v1482 h_v4 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1483, s78, hinv78, h_v1483⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1481 dropping h_v1482 he_v1483 e_v1483 v1482
            step as ⟨e_v1484, he_v1484⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v1484 (by rw [he_v1484]; rfl) h_v1481 h_v1483 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1484, s79, hinv79, h_v1484⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_v1481 h_v1483 he_v1484 e_v1484 v1481 v1483
            ite_done hinv79 hG with (eo_ite_true_rep _ hx_1481 h_v1484)
          · ite_branch hbv_1481
            step as ⟨e_v1485, he_v1485⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s75 e_v1485 (by rw [he_v1485]; exact empty_args) hinv75 h64 as ⟨v1485, s76, hinv76, h_v1485⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping he_v1485 e_v1485
            step as ⟨e_v1486, he_v1486⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v1486 (by rw [he_v1486]; rfl) h_v1485 h_v4 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1486, s77, hinv77, h_v1486⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_v1485 he_v1486 e_v1486 v1485
            ite_done hinv77 hG with (eo_ite_false_rep _ hx_1481 h_v1486)
          · ite_branch hbv_1481
            ite_stuck hinv75 hG with hx_1481)
        store_step with h_ite_v1487 as ⟨v1487, s76, hinv76, h_v1487⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 dropping h_ite_v1487 hinv75 s75
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s76 0#u32 (0) (by scalar_tac) hinv76 h64 as ⟨v1488, s77, hinv77, h_v1488⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 h_v1480 h_v1487 dropping hinv76 s76
        step as ⟨e_v1489, he_v1489⟩
        store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s77 e_v1489 (by rw [he_v1489]; rfl) h_v1480 h_v1487 h_v1488 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1489, s78, hinv78, h_v1489⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1479 dropping h_v1480 h_v1487 h_v1488 he_v1489 hinv77 e_v1489 s77 v1480 v1487 v1488
        store_step with Store.apply_mk_rep s78 v1479 v1489 _ _ hinv78 h64 h_v1479 h_v1489 as ⟨v1490, s79, hinv79, h_v1490⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 dropping h_v1479 h_v1489 hinv78 s78 v1479 v1489
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s79 0#u32 (0) (by scalar_tac) hinv79 h64 as ⟨v1491, s80, hinv80, h_v1491⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1490 dropping hinv79 s79
        store_step with Store.apply_mk_rep s80 v1490 v1491 _ _ hinv80 h64 h_v1490 h_v1491 as ⟨v1492, s81, hinv81, h_v1492⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 dropping h_v1490 h_v1491 hinv80 s80 v1490 v1491
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s81 1#u32 (1) (by scalar_tac) hinv81 h64 as ⟨v1493, s82, hinv82, h_v1493⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 dropping hinv81 s81
        have h_ite_v1600 := (show if_167_eo__24eo_5fprog_5fconcat_5fcprop s82 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s82.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_167_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s82
          rcases Store.boolean_value_term h_a0 with ⟨hx_1494, hbv_1494⟩ | ⟨hx_1494, hbv_1494⟩ | ⟨hx_1494, hbv_1494⟩
          · ite_branch hbv_1494
            step as ⟨e_v1494, he_v1494⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s82 e_v1494 (by rw [he_v1494]; exact empty_args) hinv82 h64 as ⟨v1494, s83, hinv83, h_v1494⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping he_v1494 e_v1494
            step as ⟨e_v1495, he_v1495⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v1495 (by rw [he_v1495]; exact empty_args) hinv83 h64 as ⟨v1495, s84, hinv84, h_v1495⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 dropping he_v1495 e_v1495
            have h_ite_v1544 := (show if_160_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_160_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s84
              rcases Store.boolean_value_term h_a0 with ⟨hx_1496, hbv_1496⟩ | ⟨hx_1496, hbv_1496⟩ | ⟨hx_1496, hbv_1496⟩
              · ite_branch hbv_1496
                step as ⟨e_v1496, he_v1496⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1496 (by rw [he_v1496]; exact empty_args) hinv84 h64 as ⟨v1496, s85, hinv85, h_v1496⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping he_v1496 e_v1496
                have h_ite_v1503 := (show if_155_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_155_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s85
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1497, hbv_1497⟩ | ⟨hx_1497, hbv_1497⟩ | ⟨hx_1497, hbv_1497⟩
                  · ite_branch hbv_1497
                    step as ⟨e_v1497, he_v1497⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1497 (by rw [he_v1497]; exact empty_args) hinv85 h64 as ⟨v1497, s86, hinv86, h_v1497⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 dropping he_v1497 e_v1497
                    step as ⟨e_v1498, he_v1498⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v1498 (by rw [he_v1498]; exact empty_args) hinv86 h64 as ⟨v1498, s87, hinv87, h_v1498⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 h_v1497 dropping he_v1498 e_v1498
                    step as ⟨e_v1499, he_v1499⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1499 (by rw [he_v1499]; rfl) h_v1498 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1499, s88, hinv88, h_v1499⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 h_v1497 dropping h_v1498 he_v1499 e_v1499 v1498
                    step as ⟨e_v1500, he_v1500⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1500 (by rw [he_v1500]; rfl) h_v1497 h_v1499 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1500, s89, hinv89, h_v1500⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 dropping h_v1497 h_v1499 he_v1500 e_v1500 v1497 v1499
                    ite_done hinv89 hG with (eo_ite_true_rep _ hx_1497 h_v1500)
                  · ite_branch hbv_1497
                    step as ⟨e_v1501, he_v1501⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1501 (by rw [he_v1501]; exact empty_args) hinv85 h64 as ⟨v1501, s86, hinv86, h_v1501⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 dropping he_v1501 e_v1501
                    step as ⟨e_v1502, he_v1502⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1502 (by rw [he_v1502]; rfl) h_v1501 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1502, s87, hinv87, h_v1502⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 dropping h_v1501 he_v1502 e_v1502 v1501
                    ite_done hinv87 hG with (eo_ite_false_rep _ hx_1497 h_v1502)
                  · ite_branch hbv_1497
                    ite_stuck hinv85 hG with hx_1497)
                store_step with h_ite_v1503 as ⟨v1503, s86, hinv86, h_v1503⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 dropping h_ite_v1503
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v1504, s87, hinv87, h_v1504⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1496 h_v1503 dropping
                step as ⟨e_v1505, he_v1505⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1505 (by rw [he_v1505]; rfl) h_v1496 h_v1503 h_v1504 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1505, s88, hinv88, h_v1505⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping h_v1496 h_v1503 h_v1504 he_v1505 e_v1505 v1496 v1503 v1504
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s88 0#u32 (0) (by scalar_tac) hinv88 h64 as ⟨v1506, s89, hinv89, h_v1506⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 dropping
                step as ⟨e_v1507, he_v1507⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1507 (by rw [he_v1507]; exact empty_args) hinv89 h64 as ⟨v1507, s90, hinv90, h_v1507⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 dropping he_v1507 e_v1507
                have h_ite_v1514 := (show if_156_eo__24eo_5fprog_5fconcat_5fcprop s90 a0 v4 ⦃ r s' => s'.Inv ∧ s90.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_156_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s90
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1508, hbv_1508⟩ | ⟨hx_1508, hbv_1508⟩ | ⟨hx_1508, hbv_1508⟩
                  · ite_branch hbv_1508
                    step as ⟨e_v1508, he_v1508⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1508 (by rw [he_v1508]; exact empty_args) hinv90 h64 as ⟨v1508, s91, hinv91, h_v1508⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping he_v1508 e_v1508
                    step as ⟨e_v1509, he_v1509⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s91 e_v1509 (by rw [he_v1509]; exact empty_args) hinv91 h64 as ⟨v1509, s92, hinv92, h_v1509⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1508 dropping he_v1509 e_v1509
                    step as ⟨e_v1510, he_v1510⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v1510 (by rw [he_v1510]; rfl) h_v1509 h_v4 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1510, s93, hinv93, h_v1510⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1508 dropping h_v1509 he_v1510 e_v1510 v1509
                    step as ⟨e_v1511, he_v1511⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s93 e_v1511 (by rw [he_v1511]; rfl) h_v1508 h_v1510 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1511, s94, hinv94, h_v1511⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_v1508 h_v1510 he_v1511 e_v1511 v1508 v1510
                    ite_done hinv94 hG with (eo_ite_true_rep _ hx_1508 h_v1511)
                  · ite_branch hbv_1508
                    step as ⟨e_v1512, he_v1512⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1512 (by rw [he_v1512]; exact empty_args) hinv90 h64 as ⟨v1512, s91, hinv91, h_v1512⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping he_v1512 e_v1512
                    step as ⟨e_v1513, he_v1513⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1513 (by rw [he_v1513]; rfl) h_v1512 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1513, s92, hinv92, h_v1513⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_v1512 he_v1513 e_v1513 v1512
                    ite_done hinv92 hG with (eo_ite_false_rep _ hx_1508 h_v1513)
                  · ite_branch hbv_1508
                    ite_stuck hinv90 hG with hx_1508)
                store_step with h_ite_v1514 as ⟨v1514, s91, hinv91, h_v1514⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 dropping h_ite_v1514
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by scalar_tac) hinv91 h64 as ⟨v1515, s92, hinv92, h_v1515⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1507 h_v1514 dropping
                step as ⟨e_v1516, he_v1516⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1516 (by rw [he_v1516]; rfl) h_v1507 h_v1514 h_v1515 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1516, s93, hinv93, h_v1516⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1507 h_v1514 h_v1515 he_v1516 e_v1516 v1507 v1514 v1515
                step as ⟨e_v1517, he_v1517⟩
                store_step with Store.builtin_spec_len s93 e_v1517 (by rw [he_v1517]; rfl) h_v1516 hinv93 h64 as ⟨v1517, s94, hinv94, h_v1517⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1516 he_v1517 e_v1517 v1516
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s94 2#u32 (-2) (by scalar_tac) hinv94 h64 as ⟨v1518, s95, hinv95, h_v1518⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 h_v1517 dropping
                step as ⟨e_v1519, he_v1519⟩
                store_step with Store.builtin_spec_add s95 e_v1519 (by rw [he_v1519]; rfl) h_v1517 h_v1518 hinv95 h64 as ⟨v1519, s96, hinv96, h_v1519⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1505 h_v1506 dropping h_v1517 h_v1518 he_v1519 e_v1519 v1517 v1518
                step as ⟨e_v1520, he_v1520⟩
                store_step with Store.builtin_spec_extract s96 e_v1520 (by rw [he_v1520]; rfl) h_v1505 h_v1506 h_v1519 hinv96 h64 as ⟨v1520, s97, hinv97, h_v1520⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping h_v1505 h_v1506 h_v1519 he_v1520 e_v1520 v1505 v1506 v1519
                ite_done hinv97 hG with (eo_ite_true_rep _ hx_1496 h_v1520)
              · ite_branch hbv_1496
                step as ⟨e_v1521, he_v1521⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1521 (by rw [he_v1521]; exact empty_args) hinv84 h64 as ⟨v1521, s85, hinv85, h_v1521⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping he_v1521 e_v1521
                have h_ite_v1528 := (show if_157_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v4 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_157_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s85
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩
                  · ite_branch hbv_1522
                    step as ⟨e_v1522, he_v1522⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1522 (by rw [he_v1522]; exact empty_args) hinv85 h64 as ⟨v1522, s86, hinv86, h_v1522⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 dropping he_v1522 e_v1522
                    step as ⟨e_v1523, he_v1523⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v1523 (by rw [he_v1523]; exact empty_args) hinv86 h64 as ⟨v1523, s87, hinv87, h_v1523⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 h_v1522 dropping he_v1523 e_v1523
                    step as ⟨e_v1524, he_v1524⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1524 (by rw [he_v1524]; rfl) h_v1523 h_v4 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1524, s88, hinv88, h_v1524⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 h_v1522 dropping h_v1523 he_v1524 e_v1524 v1523
                    step as ⟨e_v1525, he_v1525⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1525 (by rw [he_v1525]; rfl) h_v1522 h_v1524 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1525, s89, hinv89, h_v1525⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 dropping h_v1522 h_v1524 he_v1525 e_v1525 v1522 v1524
                    ite_done hinv89 hG with (eo_ite_true_rep _ hx_1522 h_v1525)
                  · ite_branch hbv_1522
                    step as ⟨e_v1526, he_v1526⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1526 (by rw [he_v1526]; exact empty_args) hinv85 h64 as ⟨v1526, s86, hinv86, h_v1526⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 dropping he_v1526 e_v1526
                    step as ⟨e_v1527, he_v1527⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1527 (by rw [he_v1527]; rfl) h_v1526 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1527, s87, hinv87, h_v1527⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 dropping h_v1526 he_v1527 e_v1527 v1526
                    ite_done hinv87 hG with (eo_ite_false_rep _ hx_1522 h_v1527)
                  · ite_branch hbv_1522
                    ite_stuck hinv85 hG with hx_1522)
                store_step with h_ite_v1528 as ⟨v1528, s86, hinv86, h_v1528⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 dropping h_ite_v1528
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s86 0#u32 (0) (by scalar_tac) hinv86 h64 as ⟨v1529, s87, hinv87, h_v1529⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1521 h_v1528 dropping
                step as ⟨e_v1530, he_v1530⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1530 (by rw [he_v1530]; rfl) h_v1521 h_v1528 h_v1529 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1530, s88, hinv88, h_v1530⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping h_v1521 h_v1528 h_v1529 he_v1530 e_v1530 v1521 v1528 v1529
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s88 1#u32 (1) (by scalar_tac) hinv88 h64 as ⟨v1531, s89, hinv89, h_v1531⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 dropping
                step as ⟨e_v1532, he_v1532⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1532 (by rw [he_v1532]; exact empty_args) hinv89 h64 as ⟨v1532, s90, hinv90, h_v1532⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 dropping he_v1532 e_v1532
                have h_ite_v1539 := (show if_158_eo__24eo_5fprog_5fconcat_5fcprop s90 a0 v4 ⦃ r s' => s'.Inv ∧ s90.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_158_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s90
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1533, hbv_1533⟩ | ⟨hx_1533, hbv_1533⟩ | ⟨hx_1533, hbv_1533⟩
                  · ite_branch hbv_1533
                    step as ⟨e_v1533, he_v1533⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1533 (by rw [he_v1533]; exact empty_args) hinv90 h64 as ⟨v1533, s91, hinv91, h_v1533⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping he_v1533 e_v1533
                    step as ⟨e_v1534, he_v1534⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s91 e_v1534 (by rw [he_v1534]; exact empty_args) hinv91 h64 as ⟨v1534, s92, hinv92, h_v1534⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1533 dropping he_v1534 e_v1534
                    step as ⟨e_v1535, he_v1535⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s92 e_v1535 (by rw [he_v1535]; rfl) h_v1534 h_v4 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1535, s93, hinv93, h_v1535⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1533 dropping h_v1534 he_v1535 e_v1535 v1534
                    step as ⟨e_v1536, he_v1536⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s93 e_v1536 (by rw [he_v1536]; rfl) h_v1533 h_v1535 hinv93 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1536, s94, hinv94, h_v1536⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_v1533 h_v1535 he_v1536 e_v1536 v1533 v1535
                    ite_done hinv94 hG with (eo_ite_true_rep _ hx_1533 h_v1536)
                  · ite_branch hbv_1533
                    step as ⟨e_v1537, he_v1537⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1537 (by rw [he_v1537]; exact empty_args) hinv90 h64 as ⟨v1537, s91, hinv91, h_v1537⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping he_v1537 e_v1537
                    step as ⟨e_v1538, he_v1538⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1538 (by rw [he_v1538]; rfl) h_v1537 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1538, s92, hinv92, h_v1538⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_v1537 he_v1538 e_v1538 v1537
                    ite_done hinv92 hG with (eo_ite_false_rep _ hx_1533 h_v1538)
                  · ite_branch hbv_1533
                    ite_stuck hinv90 hG with hx_1533)
                store_step with h_ite_v1539 as ⟨v1539, s91, hinv91, h_v1539⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 dropping h_ite_v1539
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s91 0#u32 (0) (by scalar_tac) hinv91 h64 as ⟨v1540, s92, hinv92, h_v1540⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 h_v1532 h_v1539 dropping
                step as ⟨e_v1541, he_v1541⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1541 (by rw [he_v1541]; rfl) h_v1532 h_v1539 h_v1540 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1541, s93, hinv93, h_v1541⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 dropping h_v1532 h_v1539 h_v1540 he_v1541 e_v1541 v1532 v1539 v1540
                step as ⟨e_v1542, he_v1542⟩
                store_step with Store.builtin_spec_len s93 e_v1542 (by rw [he_v1542]; rfl) h_v1541 hinv93 h64 as ⟨v1542, s94, hinv94, h_v1542⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 h_v1530 h_v1531 dropping h_v1541 he_v1542 e_v1542 v1541
                step as ⟨e_v1543, he_v1543⟩
                store_step with Store.builtin_spec_extract s94 e_v1543 (by rw [he_v1543]; rfl) h_v1530 h_v1531 h_v1542 hinv94 h64 as ⟨v1543, s95, hinv95, h_v1543⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping h_v1530 h_v1531 h_v1542 he_v1543 e_v1543 v1530 v1531 v1542
                ite_done hinv95 hG with (eo_ite_false_rep _ hx_1496 h_v1543)
              · ite_branch hbv_1496
                ite_stuck hinv84 hG with hx_1496)
            store_step with h_ite_v1544 as ⟨v1544, s85, hinv85, h_v1544⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 h_v1495 dropping h_ite_v1544
            step as ⟨e_v1545, he_v1545⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1545 (by rw [he_v1545]; rfl) h_v1495 h_v1544 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1545, s86, hinv86, h_v1545⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 dropping h_v1495 h_v1544 he_v1545 e_v1545 v1495 v1544
            store_step with ih.eo__24str_5fflatten s86 v1545 _ hinv86 h64 (hG.rem hrem) h_v1545 as ⟨v1546, s87, hinv87, h_v1546⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1494 dropping h_v1545 v1545
            step as ⟨e_v1547, he_v1547⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1547 (by rw [he_v1547]; rfl) h_v1494 h_v1546 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1547, s88, hinv88, h_v1547⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1494 h_v1546 he_v1547 e_v1547 v1494 v1546
            ite_done hinv88 hG with (eo_ite_true_rep _ hx_1494 h_v1547)
          · ite_branch hbv_1494
            step as ⟨e_v1548, he_v1548⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s82 e_v1548 (by rw [he_v1548]; exact empty_args) hinv82 h64 as ⟨v1548, s83, hinv83, h_v1548⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping he_v1548 e_v1548
            have h_ite_v1597 := (show if_166_eo__24eo_5fprog_5fconcat_5fcprop s83 a0 a0 v4 ⦃ r s' => s'.Inv ∧ s83.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_166_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s83
              rcases Store.boolean_value_term h_a0 with ⟨hx_1549, hbv_1549⟩ | ⟨hx_1549, hbv_1549⟩ | ⟨hx_1549, hbv_1549⟩
              · ite_branch hbv_1549
                step as ⟨e_v1549, he_v1549⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v1549 (by rw [he_v1549]; exact empty_args) hinv83 h64 as ⟨v1549, s84, hinv84, h_v1549⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping he_v1549 e_v1549
                have h_ite_v1556 := (show if_161_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_161_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s84
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1550, hbv_1550⟩ | ⟨hx_1550, hbv_1550⟩ | ⟨hx_1550, hbv_1550⟩
                  · ite_branch hbv_1550
                    step as ⟨e_v1550, he_v1550⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1550 (by rw [he_v1550]; exact empty_args) hinv84 h64 as ⟨v1550, s85, hinv85, h_v1550⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 dropping he_v1550 e_v1550
                    step as ⟨e_v1551, he_v1551⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1551 (by rw [he_v1551]; exact empty_args) hinv85 h64 as ⟨v1551, s86, hinv86, h_v1551⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 h_v1550 dropping he_v1551 e_v1551
                    step as ⟨e_v1552, he_v1552⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1552 (by rw [he_v1552]; rfl) h_v1551 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1552, s87, hinv87, h_v1552⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 h_v1550 dropping h_v1551 he_v1552 e_v1552 v1551
                    step as ⟨e_v1553, he_v1553⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1553 (by rw [he_v1553]; rfl) h_v1550 h_v1552 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1553, s88, hinv88, h_v1553⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 dropping h_v1550 h_v1552 he_v1553 e_v1553 v1550 v1552
                    ite_done hinv88 hG with (eo_ite_true_rep _ hx_1550 h_v1553)
                  · ite_branch hbv_1550
                    step as ⟨e_v1554, he_v1554⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1554 (by rw [he_v1554]; exact empty_args) hinv84 h64 as ⟨v1554, s85, hinv85, h_v1554⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 dropping he_v1554 e_v1554
                    step as ⟨e_v1555, he_v1555⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1555 (by rw [he_v1555]; rfl) h_v1554 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1555, s86, hinv86, h_v1555⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 dropping h_v1554 he_v1555 e_v1555 v1554
                    ite_done hinv86 hG with (eo_ite_false_rep _ hx_1550 h_v1555)
                  · ite_branch hbv_1550
                    ite_stuck hinv84 hG with hx_1550)
                store_step with h_ite_v1556 as ⟨v1556, s85, hinv85, h_v1556⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 dropping h_ite_v1556
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v1557, s86, hinv86, h_v1557⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1549 h_v1556 dropping
                step as ⟨e_v1558, he_v1558⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1558 (by rw [he_v1558]; rfl) h_v1549 h_v1556 h_v1557 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1558, s87, hinv87, h_v1558⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping h_v1549 h_v1556 h_v1557 he_v1558 e_v1558 v1549 v1556 v1557
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s87 0#u32 (0) (by scalar_tac) hinv87 h64 as ⟨v1559, s88, hinv88, h_v1559⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 dropping
                step as ⟨e_v1560, he_v1560⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s88 e_v1560 (by rw [he_v1560]; exact empty_args) hinv88 h64 as ⟨v1560, s89, hinv89, h_v1560⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 dropping he_v1560 e_v1560
                have h_ite_v1567 := (show if_162_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_162_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s89
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1561, hbv_1561⟩ | ⟨hx_1561, hbv_1561⟩ | ⟨hx_1561, hbv_1561⟩
                  · ite_branch hbv_1561
                    step as ⟨e_v1561, he_v1561⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1561 (by rw [he_v1561]; exact empty_args) hinv89 h64 as ⟨v1561, s90, hinv90, h_v1561⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 dropping he_v1561 e_v1561
                    step as ⟨e_v1562, he_v1562⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1562 (by rw [he_v1562]; exact empty_args) hinv90 h64 as ⟨v1562, s91, hinv91, h_v1562⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 h_v1561 dropping he_v1562 e_v1562
                    step as ⟨e_v1563, he_v1563⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1563 (by rw [he_v1563]; rfl) h_v1562 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1563, s92, hinv92, h_v1563⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 h_v1561 dropping h_v1562 he_v1563 e_v1563 v1562
                    step as ⟨e_v1564, he_v1564⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1564 (by rw [he_v1564]; rfl) h_v1561 h_v1563 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1564, s93, hinv93, h_v1564⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_v1561 h_v1563 he_v1564 e_v1564 v1561 v1563
                    ite_done hinv93 hG with (eo_ite_true_rep _ hx_1561 h_v1564)
                  · ite_branch hbv_1561
                    step as ⟨e_v1565, he_v1565⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1565 (by rw [he_v1565]; exact empty_args) hinv89 h64 as ⟨v1565, s90, hinv90, h_v1565⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 dropping he_v1565 e_v1565
                    step as ⟨e_v1566, he_v1566⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v1566 (by rw [he_v1566]; rfl) h_v1565 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1566, s91, hinv91, h_v1566⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_v1565 he_v1566 e_v1566 v1565
                    ite_done hinv91 hG with (eo_ite_false_rep _ hx_1561 h_v1566)
                  · ite_branch hbv_1561
                    ite_stuck hinv89 hG with hx_1561)
                store_step with h_ite_v1567 as ⟨v1567, s90, hinv90, h_v1567⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 dropping h_ite_v1567
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by scalar_tac) hinv90 h64 as ⟨v1568, s91, hinv91, h_v1568⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1560 h_v1567 dropping
                step as ⟨e_v1569, he_v1569⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1569 (by rw [he_v1569]; rfl) h_v1560 h_v1567 h_v1568 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1569, s92, hinv92, h_v1569⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 dropping h_v1560 h_v1567 h_v1568 he_v1569 e_v1569 v1560 v1567 v1568
                step as ⟨e_v1570, he_v1570⟩
                store_step with Store.builtin_spec_len s92 e_v1570 (by rw [he_v1570]; rfl) h_v1569 hinv92 h64 as ⟨v1570, s93, hinv93, h_v1570⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 dropping h_v1569 he_v1570 e_v1570 v1569
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_neg_u32_spec s93 2#u32 (-2) (by scalar_tac) hinv93 h64 as ⟨v1571, s94, hinv94, h_v1571⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 h_v1570 dropping
                step as ⟨e_v1572, he_v1572⟩
                store_step with Store.builtin_spec_add s94 e_v1572 (by rw [he_v1572]; rfl) h_v1570 h_v1571 hinv94 h64 as ⟨v1572, s95, hinv95, h_v1572⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1558 h_v1559 dropping h_v1570 h_v1571 he_v1572 e_v1572 v1570 v1571
                step as ⟨e_v1573, he_v1573⟩
                store_step with Store.builtin_spec_extract s95 e_v1573 (by rw [he_v1573]; rfl) h_v1558 h_v1559 h_v1572 hinv95 h64 as ⟨v1573, s96, hinv96, h_v1573⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping h_v1558 h_v1559 h_v1572 he_v1573 hinv95 e_v1573 s95 v1558 v1559 v1572
                ite_done hinv96 hG with (eo_ite_true_rep _ hx_1549 h_v1573)
              · ite_branch hbv_1549
                step as ⟨e_v1574, he_v1574⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v1574 (by rw [he_v1574]; exact empty_args) hinv83 h64 as ⟨v1574, s84, hinv84, h_v1574⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping he_v1574 e_v1574
                have h_ite_v1581 := (show if_163_eo__24eo_5fprog_5fconcat_5fcprop s84 a0 v4 ⦃ r s' => s'.Inv ∧ s84.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_163_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s84
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1575, hbv_1575⟩ | ⟨hx_1575, hbv_1575⟩ | ⟨hx_1575, hbv_1575⟩
                  · ite_branch hbv_1575
                    step as ⟨e_v1575, he_v1575⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1575 (by rw [he_v1575]; exact empty_args) hinv84 h64 as ⟨v1575, s85, hinv85, h_v1575⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 dropping he_v1575 e_v1575
                    step as ⟨e_v1576, he_v1576⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1576 (by rw [he_v1576]; exact empty_args) hinv85 h64 as ⟨v1576, s86, hinv86, h_v1576⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 h_v1575 dropping he_v1576 e_v1576
                    step as ⟨e_v1577, he_v1577⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1577 (by rw [he_v1577]; rfl) h_v1576 h_v4 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1577, s87, hinv87, h_v1577⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 h_v1575 dropping h_v1576 he_v1577 e_v1577 v1576
                    step as ⟨e_v1578, he_v1578⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1578 (by rw [he_v1578]; rfl) h_v1575 h_v1577 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1578, s88, hinv88, h_v1578⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 dropping h_v1575 h_v1577 he_v1578 e_v1578 v1575 v1577
                    ite_done hinv88 hG with (eo_ite_true_rep _ hx_1575 h_v1578)
                  · ite_branch hbv_1575
                    step as ⟨e_v1579, he_v1579⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1579 (by rw [he_v1579]; exact empty_args) hinv84 h64 as ⟨v1579, s85, hinv85, h_v1579⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 dropping he_v1579 e_v1579
                    step as ⟨e_v1580, he_v1580⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v1580 (by rw [he_v1580]; rfl) h_v1579 h_v4 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1580, s86, hinv86, h_v1580⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 dropping h_v1579 he_v1580 e_v1580 v1579
                    ite_done hinv86 hG with (eo_ite_false_rep _ hx_1575 h_v1580)
                  · ite_branch hbv_1575
                    ite_stuck hinv84 hG with hx_1575)
                store_step with h_ite_v1581 as ⟨v1581, s85, hinv85, h_v1581⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 dropping h_ite_v1581
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s85 0#u32 (0) (by scalar_tac) hinv85 h64 as ⟨v1582, s86, hinv86, h_v1582⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1574 h_v1581 dropping
                step as ⟨e_v1583, he_v1583⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s86 e_v1583 (by rw [he_v1583]; rfl) h_v1574 h_v1581 h_v1582 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1583, s87, hinv87, h_v1583⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping h_v1574 h_v1581 h_v1582 he_v1583 e_v1583 v1574 v1581 v1582
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by scalar_tac) hinv87 h64 as ⟨v1584, s88, hinv88, h_v1584⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 dropping
                step as ⟨e_v1585, he_v1585⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s88 e_v1585 (by rw [he_v1585]; exact empty_args) hinv88 h64 as ⟨v1585, s89, hinv89, h_v1585⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 dropping he_v1585 e_v1585
                have h_ite_v1592 := (show if_164_eo__24eo_5fprog_5fconcat_5fcprop s89 a0 v4 ⦃ r s' => s'.Inv ∧ s89.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_164_eo__24eo_5fprog_5fconcat_5fcprop
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s89
                  rcases Store.boolean_value_term h_a0 with ⟨hx_1586, hbv_1586⟩ | ⟨hx_1586, hbv_1586⟩ | ⟨hx_1586, hbv_1586⟩
                  · ite_branch hbv_1586
                    step as ⟨e_v1586, he_v1586⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1586 (by rw [he_v1586]; exact empty_args) hinv89 h64 as ⟨v1586, s90, hinv90, h_v1586⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 dropping he_v1586 e_v1586
                    step as ⟨e_v1587, he_v1587⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s90 e_v1587 (by rw [he_v1587]; exact empty_args) hinv90 h64 as ⟨v1587, s91, hinv91, h_v1587⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 h_v1586 dropping he_v1587 e_v1587
                    step as ⟨e_v1588, he_v1588⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s91 e_v1588 (by rw [he_v1588]; rfl) h_v1587 h_v4 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1588, s92, hinv92, h_v1588⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 h_v1586 dropping h_v1587 he_v1588 e_v1588 v1587
                    step as ⟨e_v1589, he_v1589⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s92 e_v1589 (by rw [he_v1589]; rfl) h_v1586 h_v1588 hinv92 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1589, s93, hinv93, h_v1589⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_v1586 h_v1588 he_v1589 e_v1589 v1586 v1588
                    ite_done hinv93 hG with (eo_ite_true_rep _ hx_1586 h_v1589)
                  · ite_branch hbv_1586
                    step as ⟨e_v1590, he_v1590⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s89 e_v1590 (by rw [he_v1590]; exact empty_args) hinv89 h64 as ⟨v1590, s90, hinv90, h_v1590⟩ growing hG carrying h_a0 h_v4 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 dropping he_v1590 e_v1590
                    step as ⟨e_v1591, he_v1591⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s90 e_v1591 (by rw [he_v1591]; rfl) h_v1590 h_v4 hinv90 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1591, s91, hinv91, h_v1591⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_v1590 h_v4 he_v1591 e_v1591 v1590 v4
                    ite_done hinv91 hG with (eo_ite_false_rep _ hx_1586 h_v1591)
                  · ite_branch hbv_1586
                    ite_stuck hinv89 hG with hx_1586)
                store_step with h_ite_v1592 as ⟨v1592, s90, hinv90, h_v1592⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 dropping h_ite_v1592 h_v4 v4
                try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                store_step with Store.literal_int_u32_spec s90 0#u32 (0) (by scalar_tac) hinv90 h64 as ⟨v1593, s91, hinv91, h_v1593⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 h_v1585 h_v1592 dropping
                step as ⟨e_v1594, he_v1594⟩
                store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1594 (by rw [he_v1594]; rfl) h_v1585 h_v1592 h_v1593 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1594, s92, hinv92, h_v1594⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 dropping h_v1585 h_v1592 h_v1593 he_v1594 e_v1594 v1585 v1592 v1593
                step as ⟨e_v1595, he_v1595⟩
                store_step with Store.builtin_spec_len s92 e_v1595 (by rw [he_v1595]; rfl) h_v1594 hinv92 h64 as ⟨v1595, s93, hinv93, h_v1595⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 h_v1583 h_v1584 dropping h_v1594 he_v1595 e_v1595 v1594
                step as ⟨e_v1596, he_v1596⟩
                store_step with Store.builtin_spec_extract s93 e_v1596 (by rw [he_v1596]; rfl) h_v1583 h_v1584 h_v1595 hinv93 h64 as ⟨v1596, s94, hinv94, h_v1596⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping h_v1583 h_v1584 h_v1595 he_v1596 hinv93 e_v1596 s93 v1583 v1584 v1595
                ite_done hinv94 hG with (eo_ite_false_rep _ hx_1549 h_v1596)
              · ite_branch hbv_1549
                ite_stuck hinv83 hG with hx_1549)
            store_step with h_ite_v1597 as ⟨v1597, s84, hinv84, h_v1597⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1548 dropping h_ite_v1597 h_v4 v4
            step as ⟨e_v1598, he_v1598⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v1598 (by rw [he_v1598]; rfl) h_v1548 h_v1597 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1598, s85, hinv85, h_v1598⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1548 h_v1597 he_v1598 e_v1598 v1548 v1597
            store_step with ih.eo__24str_5fflatten s85 v1598 _ hinv85 h64 (hG.rem hrem) h_v1598 as ⟨v1599, s86, hinv86, h_v1599⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1598 v1598
            ite_done hinv86 hG with (eo_ite_false_rep _ hx_1494 h_v1599)
          · ite_branch hbv_1494
            ite_stuck hinv82 hG with hx_1494)
        store_step with h_ite_v1600 as ⟨v1600, s83, hinv83, h_v1600⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_ite_v1600 h_v4 hinv82 s82 v4
        have h_ite_v1629 := (show if_170_eo__24eo_5fprog_5fconcat_5fcprop s83 a0 a0 v7 ⦃ r s' => s'.Inv ∧ s83.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_170_eo__24eo_5fprog_5fconcat_5fcprop
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s83
          rcases Store.boolean_value_term h_a0 with ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩ | ⟨hx_1601, hbv_1601⟩
          · ite_branch hbv_1601
            step as ⟨e_v1601, he_v1601⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v1601 (by rw [he_v1601]; exact empty_args) hinv83 h64 as ⟨v1601, s84, hinv84, h_v1601⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping he_v1601 e_v1601
            step as ⟨e_v1602, he_v1602⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1602 (by rw [he_v1602]; exact empty_args) hinv84 h64 as ⟨v1602, s85, hinv85, h_v1602⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping he_v1602 e_v1602
            step as ⟨e_v1603, he_v1603⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1603 (by rw [he_v1603]; exact empty_args) hinv85 h64 as ⟨v1603, s86, hinv86, h_v1603⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 dropping he_v1603 e_v1603
            have h_ite_v1610 := (show if_168_eo__24eo_5fprog_5fconcat_5fcprop s86 a0 v7 ⦃ r s' => s'.Inv ∧ s86.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_168_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s86
              rcases Store.boolean_value_term h_a0 with ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩ | ⟨hx_1604, hbv_1604⟩
              · ite_branch hbv_1604
                step as ⟨e_v1604, he_v1604⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v1604 (by rw [he_v1604]; exact empty_args) hinv86 h64 as ⟨v1604, s87, hinv87, h_v1604⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping he_v1604 e_v1604
                step as ⟨e_v1605, he_v1605⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s87 e_v1605 (by rw [he_v1605]; exact empty_args) hinv87 h64 as ⟨v1605, s88, hinv88, h_v1605⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1604 dropping he_v1605 e_v1605
                step as ⟨e_v1606, he_v1606⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1606 (by rw [he_v1606]; rfl) h_v1605 h_v7 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1606, s89, hinv89, h_v1606⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1604 dropping h_v1605 he_v1606 e_v1606 v1605
                step as ⟨e_v1607, he_v1607⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s89 e_v1607 (by rw [he_v1607]; rfl) h_v1604 h_v1606 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1607, s90, hinv90, h_v1607⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_v1604 h_v1606 he_v1607 e_v1607 v1604 v1606
                ite_done hinv90 hG with (eo_ite_true_rep _ hx_1604 h_v1607)
              · ite_branch hbv_1604
                step as ⟨e_v1608, he_v1608⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v1608 (by rw [he_v1608]; exact empty_args) hinv86 h64 as ⟨v1608, s87, hinv87, h_v1608⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping he_v1608 e_v1608
                step as ⟨e_v1609, he_v1609⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1609 (by rw [he_v1609]; rfl) h_v1608 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1609, s88, hinv88, h_v1609⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_v1608 he_v1609 e_v1609 v1608
                ite_done hinv88 hG with (eo_ite_false_rep _ hx_1604 h_v1609)
              · ite_branch hbv_1604
                ite_stuck hinv86 hG with hx_1604)
            store_step with h_ite_v1610 as ⟨v1610, s87, hinv87, h_v1610⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 dropping h_ite_v1610
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s87 1#u32 (1) (by scalar_tac) hinv87 h64 as ⟨v1611, s88, hinv88, h_v1611⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 h_v1603 h_v1610 dropping
            step as ⟨e_v1612, he_v1612⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1612 (by rw [he_v1612]; rfl) h_v1603 h_v1610 h_v1611 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1612, s89, hinv89, h_v1612⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 h_v1602 dropping h_v1603 h_v1610 h_v1611 he_v1612 e_v1612 v1603 v1610 v1611
            step as ⟨e_v1613, he_v1613⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s89 e_v1613 (by rw [he_v1613]; rfl) h_v1602 h_v1612 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1613, s90, hinv90, h_v1613⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping h_v1602 h_v1612 he_v1613 e_v1613 v1602 v1612
            store_step with ih.eo__24str_5fflatten s90 v1613 _ hinv90 h64 (hG.rem hrem) h_v1613 as ⟨v1614, s91, hinv91, h_v1614⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1601 dropping h_v1613 v1613
            step as ⟨e_v1615, he_v1615⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s91 e_v1615 (by rw [he_v1615]; rfl) h_v1601 h_v1614 hinv91 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1615, s92, hinv92, h_v1615⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1601 h_v1614 he_v1615 e_v1615 v1601 v1614
            ite_done hinv92 hG with (eo_ite_true_rep _ hx_1601 h_v1615)
          · ite_branch hbv_1601
            step as ⟨e_v1616, he_v1616⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v1616 (by rw [he_v1616]; exact empty_args) hinv83 h64 as ⟨v1616, s84, hinv84, h_v1616⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping he_v1616 e_v1616
            step as ⟨e_v1617, he_v1617⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v1617 (by rw [he_v1617]; exact empty_args) hinv84 h64 as ⟨v1617, s85, hinv85, h_v1617⟩ growing hG carrying h_a0 h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 dropping he_v1617 e_v1617
            have h_ite_v1624 := (show if_169_eo__24eo_5fprog_5fconcat_5fcprop s85 a0 v7 ⦃ r s' => s'.Inv ∧ s85.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_169_eo__24eo_5fprog_5fconcat_5fcprop
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s85
              rcases Store.boolean_value_term h_a0 with ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩ | ⟨hx_1618, hbv_1618⟩
              · ite_branch hbv_1618
                step as ⟨e_v1618, he_v1618⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1618 (by rw [he_v1618]; exact empty_args) hinv85 h64 as ⟨v1618, s86, hinv86, h_v1618⟩ growing hG carrying h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0 he_v1618 e_v1618
                step as ⟨e_v1619, he_v1619⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v1619 (by rw [he_v1619]; exact empty_args) hinv86 h64 as ⟨v1619, s87, hinv87, h_v1619⟩ growing hG carrying h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1618 dropping he_v1619 e_v1619
                step as ⟨e_v1620, he_v1620⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v1620 (by rw [he_v1620]; rfl) h_v1619 h_v7 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1620, s88, hinv88, h_v1620⟩ growing hG carrying h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1618 dropping h_v1619 he_v1620 e_v1620 v1619
                step as ⟨e_v1621, he_v1621⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v1621 (by rw [he_v1621]; rfl) h_v1618 h_v1620 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1621, s89, hinv89, h_v1621⟩ growing hG carrying h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_v1618 h_v1620 he_v1621 e_v1621 v1618 v1620
                ite_done hinv89 hG with (eo_ite_true_rep _ hx_1618 h_v1621)
              · ite_branch hbv_1618
                step as ⟨e_v1622, he_v1622⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v1622 (by rw [he_v1622]; exact empty_args) hinv85 h64 as ⟨v1622, s86, hinv86, h_v1622⟩ growing hG carrying h_v7 h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0 he_v1622 e_v1622
                step as ⟨e_v1623, he_v1623⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v1623 (by rw [he_v1623]; rfl) h_v1622 h_v7 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1623, s87, hinv87, h_v1623⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_v1622 h_v7 he_v1623 e_v1623 v1622 v7
                ite_done hinv87 hG with (eo_ite_false_rep _ hx_1618 h_v1623)
              · ite_branch hbv_1618
                ite_stuck hinv85 hG with hx_1618)
            store_step with h_ite_v1624 as ⟨v1624, s86, hinv86, h_v1624⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 dropping h_a0 h_ite_v1624 h_v7 v7
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s86 1#u32 (1) (by scalar_tac) hinv86 h64 as ⟨v1625, s87, hinv87, h_v1625⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 h_v1617 h_v1624 dropping
            step as ⟨e_v1626, he_v1626⟩
            store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s87 e_v1626 (by rw [he_v1626]; rfl) h_v1617 h_v1624 h_v1625 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1626, s88, hinv88, h_v1626⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 h_v1616 dropping h_v1617 h_v1624 h_v1625 he_v1626 e_v1626 v1617 v1624 v1625
            step as ⟨e_v1627, he_v1627⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s88 e_v1627 (by rw [he_v1627]; rfl) h_v1616 h_v1626 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1627, s89, hinv89, h_v1627⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1616 h_v1626 he_v1627 e_v1627 v1616 v1626
            store_step with ih.eo__24str_5fflatten s89 v1627 _ hinv89 h64 (hG.rem hrem) h_v1627 as ⟨v1628, s90, hinv90, h_v1628⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_v1627 v1627
            ite_done hinv90 hG with (eo_ite_false_rep _ hx_1601 h_v1628)
          · ite_branch hbv_1601
            ite_stuck hinv83 hG with hx_1601)
        store_step with h_ite_v1629 as ⟨v1629, s84, hinv84, h_v1629⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 h_v1600 dropping h_a0 h_ite_v1629 h_v7 hinv83 s83 v7
        store_step with ih.eo__24str_5foverlap_5frec s84 v1600 v1629 _ _ hinv84 h64 (hG.rem hrem) h_v1600 h_v1629 as ⟨v1630, s85, hinv85, h_v1630⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 h_v1493 dropping h_v1600 h_v1629 hinv84 s84 v1600 v1629
        step as ⟨e_v1631, he_v1631⟩
        store_step with Store.builtin_spec_add s85 e_v1631 (by rw [he_v1631]; rfl) h_v1493 h_v1630 hinv85 h64 as ⟨v1631, s86, hinv86, h_v1631⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 h_v1492 dropping h_v1493 h_v1630 he_v1631 hinv85 e_v1631 s85 v1493 v1630
        store_step with Store.apply_mk_rep s86 v1492 v1631 _ _ hinv86 h64 h_v1492 h_v1631 as ⟨v1632, s87, hinv87, h_v1632⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 dropping h_v1492 h_v1631 hinv86 s86 v1492 v1631
        store_step with ih.eo__24eo_5ftypeof s87 v1632 _ hinv87 h64 (hG.rem hrem) h_v1632 as ⟨v1633, s88, hinv88, h_v1633⟩ growing hG carrying h_v38 h_v1152 h_v1477 h_v1478 dropping h_v1632 hinv87 s87 v1632
        store_step with ih.eo__24eo_5fnil s88 v1478 v1633 _ _ hinv88 h64 (hG.rem hrem) h_v1478 h_v1633 as ⟨v1634, s89, hinv89, h_v1634⟩ growing hG carrying h_v38 h_v1152 h_v1477 dropping h_v1478 h_v1633 hinv88 s88 v1478 v1633
        store_step with Store.apply_mk_rep s89 v1477 v1634 _ _ hinv89 h64 h_v1477 h_v1634 as ⟨v1635, s90, hinv90, h_v1635⟩ growing hG carrying h_v38 h_v1152 dropping h_v1477 h_v1634 hinv89 s89 v1477 v1634
        store_step with Store.apply_mk_rep s90 v1152 v1635 _ _ hinv90 h64 h_v1152 h_v1635 as ⟨v1636, s91, hinv91, h_v1636⟩ growing hG carrying h_v38 dropping h_v1152 h_v1635 hinv90 s90 v1152 v1635
        ite_done hinv91 hG with (eo_ite_false_rep _ hx_39 h_v1636)
      · ite_branch hbv_39
        ite_stuck hinv11 hG with hx_39)
    store_step with h_ite_v1637 as ⟨v1637, s12, hinv12, h_v1637⟩ growing hG carrying h_v38 dropping h_ite_v1637 h_v24 h_v4 h_v7 hinv11 s11 v24 v4 v7
    store_step with Store.apply_mk_rep s12 v38 v1637 _ _ hinv12 h64 h_v38 h_v1637 as ⟨v1638, s13, hinv13, h_v1638⟩ growing hG carrying dropping h_v1637 h_v38 hinv12 s12 v1637 v38
    req_done hinv13 hG with h_v1638 using hq_v36)
  store_step with h_req_v1639 as ⟨v1639, s14, hinv14, h_v1639⟩ growing hG carrying dropping h_req_v1639 h_v24 h_v36 h_v4 h_v7 hinv9 s9 v24 v36 v4 v7
  case_done hinv14 hG with h_v1639 in EoCases.__eo_prog_concat_cprop.case_0 using hn_a0 hn_v3 hn_v4 hn_v6 hn_v7 hn_v12 hn_v13 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24

end pathos_compiled_checker
