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

set_option maxHeartbeats 46740000 in
theorem case_0_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume.case_0
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_re_2e_2a.construct s e_v3 (by rw [he_v3]; exact empty_args) hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1 he_v3 e_v3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_consume.case_0
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping he_v5 hinv2 e_v5 s2
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s3 e_v6 (by rw [he_v6]; rfl) h_v5 h_a0 hinv3 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  store_step with ih.eo__24str_5fflatten s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v6 hinv4 s4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s5 e_v8 (by rw [he_v8]; rfl) h_v4 h_v7 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_v2 dropping h_v4 h_v7 he_v8 hinv5 e_v8 s5 v4 v7
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_v2 h_v8 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v9 v2 _ _ hinv7 h64 (hG.rem hrem) h_v9 h_v2 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v2 h_v8 dropping h_v9 hinv7 s7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_str_2eto_5fre.construct s8 e_v11 (by rw [he_v11]; exact empty_args) hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 dropping he_v11 hinv8 e_v11 s8
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s9 _ _ rfl hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 h_v11 dropping hinv9 s9
  store_step with Store.apply_rep s10 v11 v12 _ _ hinv10 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 dropping h_v11 h_v12 hinv10 s10 v11 v12
  store_step with ih.eo__24re_5frev_5fmap_5frev s11 v10 v13 _ _ hinv11 h64 (hG.rem hrem) h_v10 h_v13 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a0 h_v2 h_v8 dropping h_v10 h_v13 hinv11 s11 v10 v13
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s12 e_v15 (by rw [he_v15]; exact empty_args) hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 dropping he_v15 hinv12 e_v15 s12
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s13 e_v16 (by rw [he_v16]; exact empty_args) hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping he_v16 hinv13 e_v16 s13
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s14 e_v17 (by rw [he_v17]; rfl) h_v16 h_a0 hinv14 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping h_v16 he_v17 hinv14 e_v17 s14 v16
  store_step with ih.eo__24str_5fflatten s15 v17 _ hinv15 h64 (hG.rem hrem) h_v17 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping h_v17 hinv15 s15 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s16 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 dropping h_v15 h_v18 he_v19 hinv16 e_v19 s16 v15 v18
  store_step with ih.eo__24str_5fre_5fconsume_5frec s17 v8 v14 v19 _ _ _ hinv17 h64 (hG.rem hrem) h_v8 h_v14 h_v19 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_a0 h_v2 dropping h_v14 h_v19 h_v8 hinv17 s17 v14 v19 v8
  store_step with Store.literal_boolean_spec s18 false hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_a0 h_v2 h_v20 dropping hinv18 s18
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_eq s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_a0 h_v2 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  have h_ite_v517 := (show if_41_eo__24str_5fre_5fconsume s20 v22 a0 v2 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_41_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s20
    rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
    · ite_branch hbv_23
      store_step with Store.literal_boolean_spec s20 false hinv20 h64 as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_a0 h_v2 dropping h_v22 v22
      ite_done hinv21 hG with (eo_ite_true_rep _ hx_23 h_v23)
    · ite_branch hbv_23
      step as ⟨e_v24, he_v24⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s20 e_v24 (by rw [he_v24]; exact empty_args) hinv20 h64 as ⟨v24, s21, hinv21, h_v24⟩ growing hG carrying h_a0 h_v2 dropping h_v22 he_v24 e_v24 v22
      store_step with Store.literal_boolean_spec s21 true hinv21 h64 as ⟨v25, s22, hinv22, h_v25⟩ growing hG carrying h_a0 h_v2 h_v24 dropping
      step as ⟨e_v26, he_v26⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v26 (by rw [he_v26]; exact empty_args) hinv22 h64 as ⟨v26, s23, hinv23, h_v26⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping he_v26 e_v26
      step as ⟨e_v27, he_v27⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v27 (by rw [he_v27]; exact empty_args) hinv23 h64 as ⟨v27, s24, hinv24, h_v27⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping he_v27 e_v27
      step as ⟨e_v28, he_v28⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s24 e_v28 (by rw [he_v28]; rfl) h_v27 h_a0 hinv24 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v28, s25, hinv25, h_v28⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping h_v27 he_v28 e_v28 v27
      store_step with ih.eo__24str_5fflatten s25 v28 _ hinv25 h64 (hG.rem hrem) h_v28 as ⟨v29, s26, hinv26, h_v29⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v26 dropping h_v28 v28
      step as ⟨e_v30, he_v30⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s26 e_v30 (by rw [he_v30]; rfl) h_v26 h_v29 hinv26 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v30, s27, hinv27, h_v30⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v26 h_v29 he_v30 e_v30 v26 v29
      store_step with Store.literal_boolean_spec s27 true hinv27 h64 as ⟨v31, s28, hinv28, h_v31⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping
      store_step with ih.eo__24re_5fflatten s28 v31 v2 _ _ hinv28 h64 (hG.rem hrem) h_v31 h_v2 as ⟨v32, s29, hinv29, h_v32⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping h_v31 v31
      step as ⟨e_v33, he_v33⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s29 e_v33 (by rw [he_v33]; exact empty_args) hinv29 h64 as ⟨v33, s30, hinv30, h_v33⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 dropping he_v33 e_v33
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s30 _ _ rfl hinv30 h64 as ⟨v34, s31, hinv31, h_v34⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 h_v33 dropping
      store_step with Store.apply_rep s31 v33 v34 _ _ hinv31 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s32, hinv32, h_v35⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v32 dropping h_v33 h_v34 v33 v34
      store_step with ih.eo__24re_5frev_5fmap_5frev s32 v32 v35 _ _ hinv32 h64 (hG.rem hrem) h_v32 h_v35 as ⟨v36, s33, hinv33, h_v36⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 dropping h_v32 h_v35 v32 v35
      step as ⟨e_v37, he_v37⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s33 e_v37 (by rw [he_v37]; exact empty_args) hinv33 h64 as ⟨v37, s34, hinv34, h_v37⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 dropping he_v37 e_v37
      step as ⟨e_v38, he_v38⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s34 e_v38 (by rw [he_v38]; exact empty_args) hinv34 h64 as ⟨v38, s35, hinv35, h_v38⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping he_v38 e_v38
      step as ⟨e_v39, he_v39⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s35 e_v39 (by rw [he_v39]; rfl) h_v38 h_a0 hinv35 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v39, s36, hinv36, h_v39⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping h_v38 he_v39 e_v39 v38
      store_step with ih.eo__24str_5fflatten s36 v39 _ hinv36 h64 (hG.rem hrem) h_v39 as ⟨v40, s37, hinv37, h_v40⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 h_v37 dropping h_v39 v39
      step as ⟨e_v41, he_v41⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s37 e_v41 (by rw [he_v41]; rfl) h_v37 h_v40 hinv37 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v41, s38, hinv38, h_v41⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v30 h_v36 dropping h_v37 h_v40 he_v41 e_v41 v37 v40
      store_step with ih.eo__24str_5fre_5fconsume_5frec s38 v30 v36 v41 _ _ _ hinv38 h64 (hG.rem hrem) h_v30 h_v36 h_v41 as ⟨v42, s39, hinv39, h_v42⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v30 h_v36 h_v41 v30 v36 v41
      store_step with ih.eo__24str_5fmembership_5fre s39 v42 _ hinv39 h64 (hG.rem hrem) h_v42 as ⟨v43, s40, hinv40, h_v43⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v42 v42
      step as ⟨e_v44, he_v44⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s40 e_v44 (by rw [he_v44]; exact empty_args) hinv40 h64 as ⟨v44, s41, hinv41, h_v44⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 dropping he_v44 e_v44
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s41 _ _ rfl hinv41 h64 as ⟨v45, s42, hinv42, h_v45⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 h_v44 dropping
      store_step with Store.apply_rep s42 v44 v45 _ _ hinv42 h64 h_v44 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s43, hinv43, h_v46⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 h_v43 dropping h_v44 h_v45 v44 v45
      step as ⟨e_v47, he_v47⟩
      store_step with Store.builtin_spec_eq s43 e_v47 (by rw [he_v47]; rfl) h_v43 h_v46 hinv43 h64 as ⟨v47, s44, hinv44, h_v47⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v43 h_v46 he_v47 e_v47 v43 v46
      step as ⟨e_v48, he_v48⟩
      store_step with Store.builtin_spec_not s44 e_v48 (by rw [he_v48]; rfl) h_v47 hinv44 h64 as ⟨v48, s45, hinv45, h_v48⟩ growing hG carrying h_a0 h_v2 h_v24 h_v25 dropping h_v47 he_v48 e_v48 v47
      step as ⟨e_v49, he_v49⟩
      store_step with Store.builtin_spec_and s45 e_v49 (by rw [he_v49]; rfl) h_v25 h_v48 hinv45 h64 as ⟨v49, s46, hinv46, h_v49⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v25 h_v48 he_v49 e_v49 v25 v48
      have h_ite_v73 := (show if_1_eo__24str_5fre_5fconsume s46 v49 a0 v2 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_1_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s46
        rcases Store.boolean_value_term h_v49 with ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩ | ⟨hx_50, hbv_50⟩
        · ite_branch hbv_50
          step as ⟨e_v50, he_v50⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v50 (by rw [he_v50]; exact empty_args) hinv46 h64 as ⟨v50, s47, hinv47, h_v50⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v49 he_v50 e_v50 v49
          step as ⟨e_v51, he_v51⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v51 (by rw [he_v51]; exact empty_args) hinv47 h64 as ⟨v51, s48, hinv48, h_v51⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping he_v51 e_v51
          step as ⟨e_v52, he_v52⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v52 (by rw [he_v52]; rfl) h_v51 h_a0 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v52, s49, hinv49, h_v52⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping h_v51 he_v52 e_v52 v51
          store_step with ih.eo__24str_5fflatten s49 v52 _ hinv49 h64 (hG.rem hrem) h_v52 as ⟨v53, s50, hinv50, h_v53⟩ growing hG carrying h_a0 h_v2 h_v24 h_v50 dropping h_v52 v52
          step as ⟨e_v54, he_v54⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v54 (by rw [he_v54]; rfl) h_v50 h_v53 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v54, s51, hinv51, h_v54⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v50 h_v53 he_v54 e_v54 v50 v53
          ite_done hinv51 hG with (eo_ite_true_rep _ hx_50 h_v54)
        · ite_branch hbv_50
          step as ⟨e_v55, he_v55⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v55 (by rw [he_v55]; exact empty_args) hinv46 h64 as ⟨v55, s47, hinv47, h_v55⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v49 he_v55 e_v55 v49
          step as ⟨e_v56, he_v56⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s47 e_v56 (by rw [he_v56]; exact empty_args) hinv47 h64 as ⟨v56, s48, hinv48, h_v56⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping he_v56 e_v56
          step as ⟨e_v57, he_v57⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s48 e_v57 (by rw [he_v57]; rfl) h_v56 h_a0 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v57, s49, hinv49, h_v57⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping h_v56 he_v57 e_v57 v56
          store_step with ih.eo__24str_5fflatten s49 v57 _ hinv49 h64 (hG.rem hrem) h_v57 as ⟨v58, s50, hinv50, h_v58⟩ growing hG carrying h_a0 h_v2 h_v24 h_v55 dropping h_v57 v57
          step as ⟨e_v59, he_v59⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s50 e_v59 (by rw [he_v59]; rfl) h_v55 h_v58 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v59, s51, hinv51, h_v59⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v55 h_v58 he_v59 e_v59 v55 v58
          store_step with Store.literal_boolean_spec s51 true hinv51 h64 as ⟨v60, s52, hinv52, h_v60⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping
          store_step with ih.eo__24re_5fflatten s52 v60 v2 _ _ hinv52 h64 (hG.rem hrem) h_v60 h_v2 as ⟨v61, s53, hinv53, h_v61⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping h_v60 v60
          step as ⟨e_v62, he_v62⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s53 e_v62 (by rw [he_v62]; exact empty_args) hinv53 h64 as ⟨v62, s54, hinv54, h_v62⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 dropping he_v62 e_v62
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s54 _ _ rfl hinv54 h64 as ⟨v63, s55, hinv55, h_v63⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 h_v62 dropping
          store_step with Store.apply_rep s55 v62 v63 _ _ hinv55 h64 h_v62 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s56, hinv56, h_v64⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v61 dropping h_v62 h_v63 v62 v63
          store_step with ih.eo__24re_5frev_5fmap_5frev s56 v61 v64 _ _ hinv56 h64 (hG.rem hrem) h_v61 h_v64 as ⟨v65, s57, hinv57, h_v65⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 dropping h_v61 h_v64 v61 v64
          step as ⟨e_v66, he_v66⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s57 e_v66 (by rw [he_v66]; exact empty_args) hinv57 h64 as ⟨v66, s58, hinv58, h_v66⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 dropping he_v66 e_v66
          step as ⟨e_v67, he_v67⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s58 e_v67 (by rw [he_v67]; exact empty_args) hinv58 h64 as ⟨v67, s59, hinv59, h_v67⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping he_v67 e_v67
          step as ⟨e_v68, he_v68⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s59 e_v68 (by rw [he_v68]; rfl) h_v67 h_a0 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v68, s60, hinv60, h_v68⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping h_v67 he_v68 e_v68 v67
          store_step with ih.eo__24str_5fflatten s60 v68 _ hinv60 h64 (hG.rem hrem) h_v68 as ⟨v69, s61, hinv61, h_v69⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 h_v66 dropping h_v68 v68
          step as ⟨e_v70, he_v70⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s61 e_v70 (by rw [he_v70]; rfl) h_v66 h_v69 hinv61 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v70, s62, hinv62, h_v70⟩ growing hG carrying h_a0 h_v2 h_v24 h_v59 h_v65 dropping h_v66 h_v69 he_v70 e_v70 v66 v69
          store_step with ih.eo__24str_5fre_5fconsume_5frec s62 v59 v65 v70 _ _ _ hinv62 h64 (hG.rem hrem) h_v59 h_v65 h_v70 as ⟨v71, s63, hinv63, h_v71⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v59 h_v65 h_v70 v59 v65 v70
          store_step with ih.eo__24str_5fmembership_5fstr s63 v71 _ hinv63 h64 (hG.rem hrem) h_v71 as ⟨v72, s64, hinv64, h_v72⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_v71 v71
          ite_done hinv64 hG with (eo_ite_false_rep _ hx_50 h_v72)
        · ite_branch hbv_50
          ite_stuck hinv46 hG with hx_50)
      store_step with h_ite_v73 as ⟨v73, s47, hinv47, h_v73⟩ growing hG carrying h_a0 h_v2 h_v24 dropping h_ite_v73 h_v49 v49
      step as ⟨e_v74, he_v74⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s47 e_v74 (by rw [he_v74]; rfl) h_v24 h_v73 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v74, s48, hinv48, h_v74⟩ growing hG carrying h_a0 h_v2 dropping h_v24 h_v73 he_v74 e_v74 v24 v73
      store_step with Store.literal_boolean_spec s48 true hinv48 h64 as ⟨v75, s49, hinv49, h_v75⟩ growing hG carrying h_a0 h_v2 h_v74 dropping
      store_step with Store.literal_boolean_spec s49 true hinv49 h64 as ⟨v76, s50, hinv50, h_v76⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping
      step as ⟨e_v77, he_v77⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v77 (by rw [he_v77]; exact empty_args) hinv50 h64 as ⟨v77, s51, hinv51, h_v77⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping he_v77 e_v77
      step as ⟨e_v78, he_v78⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s51 e_v78 (by rw [he_v78]; exact empty_args) hinv51 h64 as ⟨v78, s52, hinv52, h_v78⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping he_v78 e_v78
      step as ⟨e_v79, he_v79⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s52 e_v79 (by rw [he_v79]; rfl) h_v78 h_a0 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v79, s53, hinv53, h_v79⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping h_v78 he_v79 e_v79 v78
      store_step with ih.eo__24str_5fflatten s53 v79 _ hinv53 h64 (hG.rem hrem) h_v79 as ⟨v80, s54, hinv54, h_v80⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v77 dropping h_v79 v79
      step as ⟨e_v81, he_v81⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s54 e_v81 (by rw [he_v81]; rfl) h_v77 h_v80 hinv54 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v81, s55, hinv55, h_v81⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v77 h_v80 he_v81 e_v81 v77 v80
      store_step with Store.literal_boolean_spec s55 true hinv55 h64 as ⟨v82, s56, hinv56, h_v82⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping
      store_step with ih.eo__24re_5fflatten s56 v82 v2 _ _ hinv56 h64 (hG.rem hrem) h_v82 h_v2 as ⟨v83, s57, hinv57, h_v83⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping h_v82 v82
      step as ⟨e_v84, he_v84⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s57 e_v84 (by rw [he_v84]; exact empty_args) hinv57 h64 as ⟨v84, s58, hinv58, h_v84⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 dropping he_v84 e_v84
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s58 _ _ rfl hinv58 h64 as ⟨v85, s59, hinv59, h_v85⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 h_v84 dropping
      store_step with Store.apply_rep s59 v84 v85 _ _ hinv59 h64 h_v84 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s60, hinv60, h_v86⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v83 dropping h_v84 h_v85 v84 v85
      store_step with ih.eo__24re_5frev_5fmap_5frev s60 v83 v86 _ _ hinv60 h64 (hG.rem hrem) h_v83 h_v86 as ⟨v87, s61, hinv61, h_v87⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 dropping h_v83 h_v86 v83 v86
      step as ⟨e_v88, he_v88⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s61 e_v88 (by rw [he_v88]; exact empty_args) hinv61 h64 as ⟨v88, s62, hinv62, h_v88⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 dropping he_v88 e_v88
      step as ⟨e_v89, he_v89⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s62 e_v89 (by rw [he_v89]; exact empty_args) hinv62 h64 as ⟨v89, s63, hinv63, h_v89⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping he_v89 e_v89
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s63 e_v90 (by rw [he_v90]; rfl) h_v89 h_a0 hinv63 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v90, s64, hinv64, h_v90⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping h_v89 he_v90 e_v90 v89
      store_step with ih.eo__24str_5fflatten s64 v90 _ hinv64 h64 (hG.rem hrem) h_v90 as ⟨v91, s65, hinv65, h_v91⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 h_v88 dropping h_v90 v90
      step as ⟨e_v92, he_v92⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s65 e_v92 (by rw [he_v92]; rfl) h_v88 h_v91 hinv65 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v92, s66, hinv66, h_v92⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v81 h_v87 dropping h_v88 h_v91 he_v92 e_v92 v88 v91
      store_step with ih.eo__24str_5fre_5fconsume_5frec s66 v81 v87 v92 _ _ _ hinv66 h64 (hG.rem hrem) h_v81 h_v87 h_v92 as ⟨v93, s67, hinv67, h_v93⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v81 h_v87 h_v92 v81 v87 v92
      store_step with ih.eo__24str_5fmembership_5fre s67 v93 _ hinv67 h64 (hG.rem hrem) h_v93 as ⟨v94, s68, hinv68, h_v94⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v93 v93
      step as ⟨e_v95, he_v95⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s68 e_v95 (by rw [he_v95]; exact empty_args) hinv68 h64 as ⟨v95, s69, hinv69, h_v95⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 dropping he_v95 e_v95
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s69 _ _ rfl hinv69 h64 as ⟨v96, s70, hinv70, h_v96⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 h_v95 dropping
      store_step with Store.apply_rep s70 v95 v96 _ _ hinv70 h64 h_v95 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s71, hinv71, h_v97⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 h_v94 dropping h_v95 h_v96 v95 v96
      step as ⟨e_v98, he_v98⟩
      store_step with Store.builtin_spec_eq s71 e_v98 (by rw [he_v98]; rfl) h_v94 h_v97 hinv71 h64 as ⟨v98, s72, hinv72, h_v98⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v94 h_v97 he_v98 e_v98 v94 v97
      step as ⟨e_v99, he_v99⟩
      store_step with Store.builtin_spec_not s72 e_v99 (by rw [he_v99]; rfl) h_v98 hinv72 h64 as ⟨v99, s73, hinv73, h_v99⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v76 dropping h_v98 he_v99 e_v99 v98
      step as ⟨e_v100, he_v100⟩
      store_step with Store.builtin_spec_and s73 e_v100 (by rw [he_v100]; rfl) h_v76 h_v99 hinv73 h64 as ⟨v100, s74, hinv74, h_v100⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v76 h_v99 he_v100 e_v100 v76 v99
      have h_ite_v125 := (show if_3_eo__24str_5fre_5fconsume s74 v100 v2 a0 ⦃ r s' => s'.Inv ∧ s74.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_3_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s74
        rcases Store.boolean_value_term h_v100 with ⟨hx_101, hbv_101⟩ | ⟨hx_101, hbv_101⟩ | ⟨hx_101, hbv_101⟩
        · ite_branch hbv_101
          store_step with Store.literal_boolean_spec s74 true hinv74 h64 as ⟨v101, s75, hinv75, h_v101⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v100 v100
          store_step with ih.eo__24re_5fflatten s75 v101 v2 _ _ hinv75 h64 (hG.rem hrem) h_v101 h_v2 as ⟨v102, s76, hinv76, h_v102⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v101 v101
          step as ⟨e_v103, he_v103⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s76 e_v103 (by rw [he_v103]; exact empty_args) hinv76 h64 as ⟨v103, s77, hinv77, h_v103⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v102 dropping he_v103 e_v103
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v104, s78, hinv78, h_v104⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v102 h_v103 dropping
          store_step with Store.apply_rep s78 v103 v104 _ _ hinv78 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s79, hinv79, h_v105⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v102 dropping h_v103 h_v104 v103 v104
          store_step with ih.eo__24re_5frev_5fmap_5frev s79 v102 v105 _ _ hinv79 h64 (hG.rem hrem) h_v102 h_v105 as ⟨v106, s80, hinv80, h_v106⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v102 h_v105 v102 v105
          ite_done hinv80 hG with (eo_ite_true_rep _ hx_101 h_v106)
        · ite_branch hbv_101
          step as ⟨e_v107, he_v107⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v107 (by rw [he_v107]; exact empty_args) hinv74 h64 as ⟨v107, s75, hinv75, h_v107⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v100 he_v107 e_v107 v100
          step as ⟨e_v108, he_v108⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s75 e_v108 (by rw [he_v108]; exact empty_args) hinv75 h64 as ⟨v108, s76, hinv76, h_v108⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v107 dropping he_v108 e_v108
          step as ⟨e_v109, he_v109⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s76 e_v109 (by rw [he_v109]; rfl) h_v108 h_a0 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v109, s77, hinv77, h_v109⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v107 dropping h_v108 he_v109 e_v109 v108
          store_step with ih.eo__24str_5fflatten s77 v109 _ hinv77 h64 (hG.rem hrem) h_v109 as ⟨v110, s78, hinv78, h_v110⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v107 dropping h_v109 v109
          step as ⟨e_v111, he_v111⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s78 e_v111 (by rw [he_v111]; rfl) h_v107 h_v110 hinv78 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v111, s79, hinv79, h_v111⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v107 h_v110 he_v111 e_v111 v107 v110
          store_step with Store.literal_boolean_spec s79 true hinv79 h64 as ⟨v112, s80, hinv80, h_v112⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 dropping
          store_step with ih.eo__24re_5fflatten s80 v112 v2 _ _ hinv80 h64 (hG.rem hrem) h_v112 h_v2 as ⟨v113, s81, hinv81, h_v113⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 dropping h_v112 v112
          step as ⟨e_v114, he_v114⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s81 e_v114 (by rw [he_v114]; exact empty_args) hinv81 h64 as ⟨v114, s82, hinv82, h_v114⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v113 dropping he_v114 e_v114
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s82 _ _ rfl hinv82 h64 as ⟨v115, s83, hinv83, h_v115⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v113 h_v114 dropping
          store_step with Store.apply_rep s83 v114 v115 _ _ hinv83 h64 h_v114 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s84, hinv84, h_v116⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v113 dropping h_v114 h_v115 v114 v115
          store_step with ih.eo__24re_5frev_5fmap_5frev s84 v113 v116 _ _ hinv84 h64 (hG.rem hrem) h_v113 h_v116 as ⟨v117, s85, hinv85, h_v117⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 dropping h_v113 h_v116 v113 v116
          step as ⟨e_v118, he_v118⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v118 (by rw [he_v118]; exact empty_args) hinv85 h64 as ⟨v118, s86, hinv86, h_v118⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v117 dropping he_v118 e_v118
          step as ⟨e_v119, he_v119⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s86 e_v119 (by rw [he_v119]; exact empty_args) hinv86 h64 as ⟨v119, s87, hinv87, h_v119⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v117 h_v118 dropping he_v119 e_v119
          step as ⟨e_v120, he_v120⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s87 e_v120 (by rw [he_v120]; rfl) h_v119 h_a0 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v120, s88, hinv88, h_v120⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v117 h_v118 dropping h_v119 he_v120 e_v120 v119
          store_step with ih.eo__24str_5fflatten s88 v120 _ hinv88 h64 (hG.rem hrem) h_v120 as ⟨v121, s89, hinv89, h_v121⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v117 h_v118 dropping h_v120 v120
          step as ⟨e_v122, he_v122⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s89 e_v122 (by rw [he_v122]; rfl) h_v118 h_v121 hinv89 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v122, s90, hinv90, h_v122⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 h_v111 h_v117 dropping h_v118 h_v121 he_v122 e_v122 v118 v121
          store_step with ih.eo__24str_5fre_5fconsume_5frec s90 v111 v117 v122 _ _ _ hinv90 h64 (hG.rem hrem) h_v111 h_v117 h_v122 as ⟨v123, s91, hinv91, h_v123⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v111 h_v117 h_v122 v111 v117 v122
          store_step with ih.eo__24str_5fmembership_5fre s91 v123 _ hinv91 h64 (hG.rem hrem) h_v123 as ⟨v124, s92, hinv92, h_v124⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_v123 v123
          ite_done hinv92 hG with (eo_ite_false_rep _ hx_101 h_v124)
        · ite_branch hbv_101
          ite_stuck hinv74 hG with hx_101)
      store_step with h_ite_v125 as ⟨v125, s75, hinv75, h_v125⟩ growing hG carrying h_a0 h_v2 h_v74 h_v75 dropping h_ite_v125 h_v100 v100
      store_step with ih.eo__24re_5fflatten s75 v75 v125 _ _ hinv75 h64 (hG.rem hrem) h_v75 h_v125 as ⟨v126, s76, hinv76, h_v126⟩ growing hG carrying h_a0 h_v2 h_v74 dropping h_v125 h_v75 v125 v75
      step as ⟨e_v127, he_v127⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s76 e_v127 (by rw [he_v127]; exact empty_args) hinv76 h64 as ⟨v127, s77, hinv77, h_v127⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 dropping he_v127 e_v127
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v128, s78, hinv78, h_v128⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 h_v127 dropping
      store_step with Store.apply_rep s78 v127 v128 _ _ hinv78 h64 h_v127 h_v128 (by ns_tac) (by ns_tac) as ⟨v129, s79, hinv79, h_v129⟩ growing hG carrying h_a0 h_v2 h_v74 h_v126 dropping h_v127 h_v128 v127 v128
      store_step with ih.eo__24re_5frev_5fmap_5frev s79 v126 v129 _ _ hinv79 h64 (hG.rem hrem) h_v126 h_v129 as ⟨v130, s80, hinv80, h_v130⟩ growing hG carrying h_a0 h_v2 h_v74 dropping h_v126 h_v129 v126 v129
      step as ⟨e_v131, he_v131⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v131 (by rw [he_v131]; exact empty_args) hinv80 h64 as ⟨v131, s81, hinv81, h_v131⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 dropping he_v131 e_v131
      store_step with Store.literal_boolean_spec s81 true hinv81 h64 as ⟨v132, s82, hinv82, h_v132⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping
      step as ⟨e_v133, he_v133⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s82 e_v133 (by rw [he_v133]; exact empty_args) hinv82 h64 as ⟨v133, s83, hinv83, h_v133⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping he_v133 e_v133
      step as ⟨e_v134, he_v134⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v134 (by rw [he_v134]; exact empty_args) hinv83 h64 as ⟨v134, s84, hinv84, h_v134⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping he_v134 e_v134
      step as ⟨e_v135, he_v135⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s84 e_v135 (by rw [he_v135]; rfl) h_v134 h_a0 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v135, s85, hinv85, h_v135⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping h_v134 he_v135 e_v135 v134
      store_step with ih.eo__24str_5fflatten s85 v135 _ hinv85 h64 (hG.rem hrem) h_v135 as ⟨v136, s86, hinv86, h_v136⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v133 dropping h_v135 v135
      step as ⟨e_v137, he_v137⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s86 e_v137 (by rw [he_v137]; rfl) h_v133 h_v136 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v137, s87, hinv87, h_v137⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v133 h_v136 he_v137 e_v137 v133 v136
      store_step with Store.literal_boolean_spec s87 true hinv87 h64 as ⟨v138, s88, hinv88, h_v138⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping
      store_step with ih.eo__24re_5fflatten s88 v138 v2 _ _ hinv88 h64 (hG.rem hrem) h_v138 h_v2 as ⟨v139, s89, hinv89, h_v139⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping h_v138 v138
      step as ⟨e_v140, he_v140⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s89 e_v140 (by rw [he_v140]; exact empty_args) hinv89 h64 as ⟨v140, s90, hinv90, h_v140⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 dropping he_v140 e_v140
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v141, s91, hinv91, h_v141⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 h_v140 dropping
      store_step with Store.apply_rep s91 v140 v141 _ _ hinv91 h64 h_v140 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s92, hinv92, h_v142⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v139 dropping h_v140 h_v141 v140 v141
      store_step with ih.eo__24re_5frev_5fmap_5frev s92 v139 v142 _ _ hinv92 h64 (hG.rem hrem) h_v139 h_v142 as ⟨v143, s93, hinv93, h_v143⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 dropping h_v139 h_v142 v139 v142
      step as ⟨e_v144, he_v144⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s93 e_v144 (by rw [he_v144]; exact empty_args) hinv93 h64 as ⟨v144, s94, hinv94, h_v144⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 dropping he_v144 e_v144
      step as ⟨e_v145, he_v145⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s94 e_v145 (by rw [he_v145]; exact empty_args) hinv94 h64 as ⟨v145, s95, hinv95, h_v145⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping he_v145 e_v145
      step as ⟨e_v146, he_v146⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v146 (by rw [he_v146]; rfl) h_v145 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v146, s96, hinv96, h_v146⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping h_v145 he_v146 e_v146 v145
      store_step with ih.eo__24str_5fflatten s96 v146 _ hinv96 h64 (hG.rem hrem) h_v146 as ⟨v147, s97, hinv97, h_v147⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 h_v144 dropping h_v146 v146
      step as ⟨e_v148, he_v148⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v148 (by rw [he_v148]; rfl) h_v144 h_v147 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v148, s98, hinv98, h_v148⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v137 h_v143 dropping h_v144 h_v147 he_v148 e_v148 v144 v147
      store_step with ih.eo__24str_5fre_5fconsume_5frec s98 v137 v143 v148 _ _ _ hinv98 h64 (hG.rem hrem) h_v137 h_v143 h_v148 as ⟨v149, s99, hinv99, h_v149⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v137 h_v143 h_v148 v137 v143 v148
      store_step with ih.eo__24str_5fmembership_5fre s99 v149 _ hinv99 h64 (hG.rem hrem) h_v149 as ⟨v150, s100, hinv100, h_v150⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v149 v149
      step as ⟨e_v151, he_v151⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s100 e_v151 (by rw [he_v151]; exact empty_args) hinv100 h64 as ⟨v151, s101, hinv101, h_v151⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 dropping he_v151 e_v151
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s101 _ _ rfl hinv101 h64 as ⟨v152, s102, hinv102, h_v152⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 h_v151 dropping
      store_step with Store.apply_rep s102 v151 v152 _ _ hinv102 h64 h_v151 h_v152 (by ns_tac) (by ns_tac) as ⟨v153, s103, hinv103, h_v153⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 h_v150 dropping h_v151 h_v152 v151 v152
      step as ⟨e_v154, he_v154⟩
      store_step with Store.builtin_spec_eq s103 e_v154 (by rw [he_v154]; rfl) h_v150 h_v153 hinv103 h64 as ⟨v154, s104, hinv104, h_v154⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v150 h_v153 he_v154 e_v154 v150 v153
      step as ⟨e_v155, he_v155⟩
      store_step with Store.builtin_spec_not s104 e_v155 (by rw [he_v155]; rfl) h_v154 hinv104 h64 as ⟨v155, s105, hinv105, h_v155⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v132 dropping h_v154 he_v155 e_v155 v154
      step as ⟨e_v156, he_v156⟩
      store_step with Store.builtin_spec_and s105 e_v156 (by rw [he_v156]; rfl) h_v132 h_v155 hinv105 h64 as ⟨v156, s106, hinv106, h_v156⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v132 h_v155 he_v156 e_v156 v132 v155
      have h_ite_v180 := (show if_5_eo__24str_5fre_5fconsume s106 v156 a0 v2 ⦃ r s' => s'.Inv ∧ s106.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_5_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s106
        rcases Store.boolean_value_term h_v156 with ⟨hx_157, hbv_157⟩ | ⟨hx_157, hbv_157⟩ | ⟨hx_157, hbv_157⟩
        · ite_branch hbv_157
          step as ⟨e_v157, he_v157⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s106 e_v157 (by rw [he_v157]; exact empty_args) hinv106 h64 as ⟨v157, s107, hinv107, h_v157⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v156 he_v157 e_v157 v156
          step as ⟨e_v158, he_v158⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s107 e_v158 (by rw [he_v158]; exact empty_args) hinv107 h64 as ⟨v158, s108, hinv108, h_v158⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping he_v158 e_v158
          step as ⟨e_v159, he_v159⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v159 (by rw [he_v159]; rfl) h_v158 h_a0 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v159, s109, hinv109, h_v159⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping h_v158 he_v159 e_v159 v158
          store_step with ih.eo__24str_5fflatten s109 v159 _ hinv109 h64 (hG.rem hrem) h_v159 as ⟨v160, s110, hinv110, h_v160⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v157 dropping h_v159 v159
          step as ⟨e_v161, he_v161⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s110 e_v161 (by rw [he_v161]; rfl) h_v157 h_v160 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v161, s111, hinv111, h_v161⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v157 h_v160 he_v161 e_v161 v157 v160
          ite_done hinv111 hG with (eo_ite_true_rep _ hx_157 h_v161)
        · ite_branch hbv_157
          step as ⟨e_v162, he_v162⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s106 e_v162 (by rw [he_v162]; exact empty_args) hinv106 h64 as ⟨v162, s107, hinv107, h_v162⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v156 he_v162 e_v162 v156
          step as ⟨e_v163, he_v163⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s107 e_v163 (by rw [he_v163]; exact empty_args) hinv107 h64 as ⟨v163, s108, hinv108, h_v163⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping he_v163 e_v163
          step as ⟨e_v164, he_v164⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s108 e_v164 (by rw [he_v164]; rfl) h_v163 h_a0 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v164, s109, hinv109, h_v164⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping h_v163 he_v164 e_v164 v163
          store_step with ih.eo__24str_5fflatten s109 v164 _ hinv109 h64 (hG.rem hrem) h_v164 as ⟨v165, s110, hinv110, h_v165⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v162 dropping h_v164 v164
          step as ⟨e_v166, he_v166⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s110 e_v166 (by rw [he_v166]; rfl) h_v162 h_v165 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v166, s111, hinv111, h_v166⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v162 h_v165 he_v166 e_v166 v162 v165
          store_step with Store.literal_boolean_spec s111 true hinv111 h64 as ⟨v167, s112, hinv112, h_v167⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping
          store_step with ih.eo__24re_5fflatten s112 v167 v2 _ _ hinv112 h64 (hG.rem hrem) h_v167 h_v2 as ⟨v168, s113, hinv113, h_v168⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping h_v167 v167
          step as ⟨e_v169, he_v169⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s113 e_v169 (by rw [he_v169]; exact empty_args) hinv113 h64 as ⟨v169, s114, hinv114, h_v169⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 dropping he_v169 e_v169
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s114 _ _ rfl hinv114 h64 as ⟨v170, s115, hinv115, h_v170⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 h_v169 dropping
          store_step with Store.apply_rep s115 v169 v170 _ _ hinv115 h64 h_v169 h_v170 (by ns_tac) (by ns_tac) as ⟨v171, s116, hinv116, h_v171⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v168 dropping h_v169 h_v170 v169 v170
          store_step with ih.eo__24re_5frev_5fmap_5frev s116 v168 v171 _ _ hinv116 h64 (hG.rem hrem) h_v168 h_v171 as ⟨v172, s117, hinv117, h_v172⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 dropping h_v168 h_v171 v168 v171
          step as ⟨e_v173, he_v173⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v173 (by rw [he_v173]; exact empty_args) hinv117 h64 as ⟨v173, s118, hinv118, h_v173⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 dropping he_v173 e_v173
          step as ⟨e_v174, he_v174⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s118 e_v174 (by rw [he_v174]; exact empty_args) hinv118 h64 as ⟨v174, s119, hinv119, h_v174⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping he_v174 e_v174
          step as ⟨e_v175, he_v175⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s119 e_v175 (by rw [he_v175]; rfl) h_v174 h_a0 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v175, s120, hinv120, h_v175⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping h_v174 he_v175 e_v175 v174
          store_step with ih.eo__24str_5fflatten s120 v175 _ hinv120 h64 (hG.rem hrem) h_v175 as ⟨v176, s121, hinv121, h_v176⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 h_v173 dropping h_v175 v175
          step as ⟨e_v177, he_v177⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s121 e_v177 (by rw [he_v177]; rfl) h_v173 h_v176 hinv121 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s122, hinv122, h_v177⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 h_v166 h_v172 dropping h_v173 h_v176 he_v177 e_v177 v173 v176
          store_step with ih.eo__24str_5fre_5fconsume_5frec s122 v166 v172 v177 _ _ _ hinv122 h64 (hG.rem hrem) h_v166 h_v172 h_v177 as ⟨v178, s123, hinv123, h_v178⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v166 h_v172 h_v177 v166 v172 v177
          store_step with ih.eo__24str_5fmembership_5fstr s123 v178 _ hinv123 h64 (hG.rem hrem) h_v178 as ⟨v179, s124, hinv124, h_v179⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_v178 v178
          ite_done hinv124 hG with (eo_ite_false_rep _ hx_157 h_v179)
        · ite_branch hbv_157
          ite_stuck hinv106 hG with hx_157)
      store_step with h_ite_v180 as ⟨v180, s107, hinv107, h_v180⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 h_v131 dropping h_ite_v180 h_v156 v156
      step as ⟨e_v181, he_v181⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s107 e_v181 (by rw [he_v181]; rfl) h_v131 h_v180 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v181, s108, hinv108, h_v181⟩ growing hG carrying h_a0 h_v2 h_v74 h_v130 dropping h_v131 h_v180 he_v181 e_v181 v131 v180
      store_step with ih.eo__24str_5fre_5fconsume_5frec s108 v74 v130 v181 _ _ _ hinv108 h64 (hG.rem hrem) h_v74 h_v130 h_v181 as ⟨v182, s109, hinv109, h_v182⟩ growing hG carrying h_a0 h_v2 dropping h_v130 h_v181 h_v74 v130 v181 v74
      store_step with Store.literal_boolean_spec s109 false hinv109 h64 as ⟨v183, s110, hinv110, h_v183⟩ growing hG carrying h_a0 h_v2 h_v182 dropping
      step as ⟨e_v184, he_v184⟩
      store_step with Store.builtin_spec_eq s110 e_v184 (by rw [he_v184]; rfl) h_v182 h_v183 hinv110 h64 as ⟨v184, s111, hinv111, h_v184⟩ growing hG carrying h_a0 h_v2 dropping h_v182 h_v183 he_v184 e_v184 v182 v183
      have h_ite_v516 := (show if_33_eo__24str_5fre_5fconsume s111 v184 a0 v2 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_33_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s111
        rcases Store.boolean_value_term h_v184 with ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩ | ⟨hx_185, hbv_185⟩
        · ite_branch hbv_185
          store_step with Store.literal_boolean_spec s111 false hinv111 h64 as ⟨v185, s112, hinv112, h_v185⟩ growing hG carrying h_a0 h_v2 dropping h_v184 v184
          ite_done hinv112 hG with (eo_ite_true_rep _ hx_185 h_v185)
        · ite_branch hbv_185
          step as ⟨e_v186, he_v186⟩
          store_step with CtorSpec.eo_str_2ein_5fre.construct s111 e_v186 (by rw [he_v186]; exact empty_args) hinv111 h64 as ⟨v186, s112, hinv112, h_v186⟩ growing hG carrying h_a0 h_v2 dropping h_v184 he_v186 e_v186 v184
          step as ⟨e_v187, he_v187⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v187 (by rw [he_v187]; exact empty_args) hinv112 h64 as ⟨v187, s113, hinv113, h_v187⟩ growing hG carrying h_a0 h_v2 h_v186 dropping he_v187 e_v187
          step as ⟨e_v188, he_v188⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s113 e_v188 (by rw [he_v188]; exact empty_args) hinv113 h64 as ⟨v188, s114, hinv114, h_v188⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping he_v188 e_v188
          store_step with Store.literal_boolean_spec s114 true hinv114 h64 as ⟨v189, s115, hinv115, h_v189⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping
          step as ⟨e_v190, he_v190⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s115 e_v190 (by rw [he_v190]; exact empty_args) hinv115 h64 as ⟨v190, s116, hinv116, h_v190⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping he_v190 e_v190
          step as ⟨e_v191, he_v191⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v191 (by rw [he_v191]; exact empty_args) hinv116 h64 as ⟨v191, s117, hinv117, h_v191⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping he_v191 e_v191
          step as ⟨e_v192, he_v192⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v192 (by rw [he_v192]; rfl) h_v191 h_a0 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v192, s118, hinv118, h_v192⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping h_v191 he_v192 e_v192 v191
          store_step with ih.eo__24str_5fflatten s118 v192 _ hinv118 h64 (hG.rem hrem) h_v192 as ⟨v193, s119, hinv119, h_v193⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v190 dropping h_v192 v192
          step as ⟨e_v194, he_v194⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v194 (by rw [he_v194]; rfl) h_v190 h_v193 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v194, s120, hinv120, h_v194⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v190 h_v193 he_v194 e_v194 v190 v193
          store_step with Store.literal_boolean_spec s120 true hinv120 h64 as ⟨v195, s121, hinv121, h_v195⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping
          store_step with ih.eo__24re_5fflatten s121 v195 v2 _ _ hinv121 h64 (hG.rem hrem) h_v195 h_v2 as ⟨v196, s122, hinv122, h_v196⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping h_v195 v195
          step as ⟨e_v197, he_v197⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s122 e_v197 (by rw [he_v197]; exact empty_args) hinv122 h64 as ⟨v197, s123, hinv123, h_v197⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 dropping he_v197 e_v197
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s123 _ _ rfl hinv123 h64 as ⟨v198, s124, hinv124, h_v198⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 h_v197 dropping
          store_step with Store.apply_rep s124 v197 v198 _ _ hinv124 h64 h_v197 h_v198 (by ns_tac) (by ns_tac) as ⟨v199, s125, hinv125, h_v199⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v196 dropping h_v197 h_v198 v197 v198
          store_step with ih.eo__24re_5frev_5fmap_5frev s125 v196 v199 _ _ hinv125 h64 (hG.rem hrem) h_v196 h_v199 as ⟨v200, s126, hinv126, h_v200⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 dropping h_v196 h_v199 v196 v199
          step as ⟨e_v201, he_v201⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s126 e_v201 (by rw [he_v201]; exact empty_args) hinv126 h64 as ⟨v201, s127, hinv127, h_v201⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 dropping he_v201 e_v201
          step as ⟨e_v202, he_v202⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s127 e_v202 (by rw [he_v202]; exact empty_args) hinv127 h64 as ⟨v202, s128, hinv128, h_v202⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping he_v202 e_v202
          step as ⟨e_v203, he_v203⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s128 e_v203 (by rw [he_v203]; rfl) h_v202 h_a0 hinv128 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v203, s129, hinv129, h_v203⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping h_v202 he_v203 e_v203 v202
          store_step with ih.eo__24str_5fflatten s129 v203 _ hinv129 h64 (hG.rem hrem) h_v203 as ⟨v204, s130, hinv130, h_v204⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 h_v201 dropping h_v203 v203
          step as ⟨e_v205, he_v205⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s130 e_v205 (by rw [he_v205]; rfl) h_v201 h_v204 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v205, s131, hinv131, h_v205⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v194 h_v200 dropping h_v201 h_v204 he_v205 e_v205 v201 v204
          store_step with ih.eo__24str_5fre_5fconsume_5frec s131 v194 v200 v205 _ _ _ hinv131 h64 (hG.rem hrem) h_v194 h_v200 h_v205 as ⟨v206, s132, hinv132, h_v206⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v194 h_v200 h_v205 v194 v200 v205
          store_step with ih.eo__24str_5fmembership_5fre s132 v206 _ hinv132 h64 (hG.rem hrem) h_v206 as ⟨v207, s133, hinv133, h_v207⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v206 v206
          step as ⟨e_v208, he_v208⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s133 e_v208 (by rw [he_v208]; exact empty_args) hinv133 h64 as ⟨v208, s134, hinv134, h_v208⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 dropping he_v208 e_v208
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s134 _ _ rfl hinv134 h64 as ⟨v209, s135, hinv135, h_v209⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 h_v208 dropping
          store_step with Store.apply_rep s135 v208 v209 _ _ hinv135 h64 h_v208 h_v209 (by ns_tac) (by ns_tac) as ⟨v210, s136, hinv136, h_v210⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 h_v207 dropping h_v208 h_v209 v208 v209
          step as ⟨e_v211, he_v211⟩
          store_step with Store.builtin_spec_eq s136 e_v211 (by rw [he_v211]; rfl) h_v207 h_v210 hinv136 h64 as ⟨v211, s137, hinv137, h_v211⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v207 h_v210 he_v211 e_v211 v207 v210
          step as ⟨e_v212, he_v212⟩
          store_step with Store.builtin_spec_not s137 e_v212 (by rw [he_v212]; rfl) h_v211 hinv137 h64 as ⟨v212, s138, hinv138, h_v212⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v189 dropping h_v211 he_v212 e_v212 v211
          step as ⟨e_v213, he_v213⟩
          store_step with Store.builtin_spec_and s138 e_v213 (by rw [he_v213]; rfl) h_v189 h_v212 hinv138 h64 as ⟨v213, s139, hinv139, h_v213⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v189 h_v212 he_v213 e_v213 v189 v212
          have h_ite_v237 := (show if_7_eo__24str_5fre_5fconsume s139 v213 a0 v2 ⦃ r s' => s'.Inv ∧ s139.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_7_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s139
            rcases Store.boolean_value_term h_v213 with ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩
            · ite_branch hbv_214
              step as ⟨e_v214, he_v214⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s139 e_v214 (by rw [he_v214]; exact empty_args) hinv139 h64 as ⟨v214, s140, hinv140, h_v214⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v213 he_v214 e_v214 v213
              step as ⟨e_v215, he_v215⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s140 e_v215 (by rw [he_v215]; exact empty_args) hinv140 h64 as ⟨v215, s141, hinv141, h_v215⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v214 dropping he_v215 e_v215
              step as ⟨e_v216, he_v216⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v216 (by rw [he_v216]; rfl) h_v215 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v216, s142, hinv142, h_v216⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v214 dropping h_v215 he_v216 e_v216 v215
              store_step with ih.eo__24str_5fflatten s142 v216 _ hinv142 h64 (hG.rem hrem) h_v216 as ⟨v217, s143, hinv143, h_v217⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v214 dropping h_v216 v216
              step as ⟨e_v218, he_v218⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v218 (by rw [he_v218]; rfl) h_v214 h_v217 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v218, s144, hinv144, h_v218⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v214 h_v217 he_v218 e_v218 v214 v217
              ite_done hinv144 hG with (eo_ite_true_rep _ hx_214 h_v218)
            · ite_branch hbv_214
              step as ⟨e_v219, he_v219⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s139 e_v219 (by rw [he_v219]; exact empty_args) hinv139 h64 as ⟨v219, s140, hinv140, h_v219⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v213 he_v219 e_v219 v213
              step as ⟨e_v220, he_v220⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s140 e_v220 (by rw [he_v220]; exact empty_args) hinv140 h64 as ⟨v220, s141, hinv141, h_v220⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v219 dropping he_v220 e_v220
              step as ⟨e_v221, he_v221⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v221 (by rw [he_v221]; rfl) h_v220 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v221, s142, hinv142, h_v221⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v219 dropping h_v220 he_v221 e_v221 v220
              store_step with ih.eo__24str_5fflatten s142 v221 _ hinv142 h64 (hG.rem hrem) h_v221 as ⟨v222, s143, hinv143, h_v222⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v219 dropping h_v221 v221
              step as ⟨e_v223, he_v223⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v223 (by rw [he_v223]; rfl) h_v219 h_v222 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v223, s144, hinv144, h_v223⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v219 h_v222 he_v223 e_v223 v219 v222
              store_step with Store.literal_boolean_spec s144 true hinv144 h64 as ⟨v224, s145, hinv145, h_v224⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 dropping
              store_step with ih.eo__24re_5fflatten s145 v224 v2 _ _ hinv145 h64 (hG.rem hrem) h_v224 h_v2 as ⟨v225, s146, hinv146, h_v225⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 dropping h_v224 v224
              step as ⟨e_v226, he_v226⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s146 e_v226 (by rw [he_v226]; exact empty_args) hinv146 h64 as ⟨v226, s147, hinv147, h_v226⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v225 dropping he_v226 e_v226
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s147 _ _ rfl hinv147 h64 as ⟨v227, s148, hinv148, h_v227⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v225 h_v226 dropping
              store_step with Store.apply_rep s148 v226 v227 _ _ hinv148 h64 h_v226 h_v227 (by ns_tac) (by ns_tac) as ⟨v228, s149, hinv149, h_v228⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v225 dropping h_v226 h_v227 v226 v227
              store_step with ih.eo__24re_5frev_5fmap_5frev s149 v225 v228 _ _ hinv149 h64 (hG.rem hrem) h_v225 h_v228 as ⟨v229, s150, hinv150, h_v229⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 dropping h_v225 h_v228 v225 v228
              step as ⟨e_v230, he_v230⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s150 e_v230 (by rw [he_v230]; exact empty_args) hinv150 h64 as ⟨v230, s151, hinv151, h_v230⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v229 dropping he_v230 e_v230
              step as ⟨e_v231, he_v231⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s151 e_v231 (by rw [he_v231]; exact empty_args) hinv151 h64 as ⟨v231, s152, hinv152, h_v231⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v229 h_v230 dropping he_v231 e_v231
              step as ⟨e_v232, he_v232⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s152 e_v232 (by rw [he_v232]; rfl) h_v231 h_a0 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v232, s153, hinv153, h_v232⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v229 h_v230 dropping h_v231 he_v232 e_v232 v231
              store_step with ih.eo__24str_5fflatten s153 v232 _ hinv153 h64 (hG.rem hrem) h_v232 as ⟨v233, s154, hinv154, h_v233⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v229 h_v230 dropping h_v232 v232
              step as ⟨e_v234, he_v234⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s154 e_v234 (by rw [he_v234]; rfl) h_v230 h_v233 hinv154 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v234, s155, hinv155, h_v234⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 h_v223 h_v229 dropping h_v230 h_v233 he_v234 e_v234 v230 v233
              store_step with ih.eo__24str_5fre_5fconsume_5frec s155 v223 v229 v234 _ _ _ hinv155 h64 (hG.rem hrem) h_v223 h_v229 h_v234 as ⟨v235, s156, hinv156, h_v235⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v223 h_v229 h_v234 v223 v229 v234
              store_step with ih.eo__24str_5fmembership_5fstr s156 v235 _ hinv156 h64 (hG.rem hrem) h_v235 as ⟨v236, s157, hinv157, h_v236⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_v235 v235
              ite_done hinv157 hG with (eo_ite_false_rep _ hx_214 h_v236)
            · ite_branch hbv_214
              ite_stuck hinv139 hG with hx_214)
          store_step with h_ite_v237 as ⟨v237, s140, hinv140, h_v237⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v188 dropping h_ite_v237 h_v213 v213
          step as ⟨e_v238, he_v238⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s140 e_v238 (by rw [he_v238]; rfl) h_v188 h_v237 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v238, s141, hinv141, h_v238⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v188 h_v237 he_v238 e_v238 v188 v237
          store_step with Store.literal_boolean_spec s141 true hinv141 h64 as ⟨v239, s142, hinv142, h_v239⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping
          store_step with Store.literal_boolean_spec s142 true hinv142 h64 as ⟨v240, s143, hinv143, h_v240⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping
          step as ⟨e_v241, he_v241⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s143 e_v241 (by rw [he_v241]; exact empty_args) hinv143 h64 as ⟨v241, s144, hinv144, h_v241⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping he_v241 e_v241
          step as ⟨e_v242, he_v242⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s144 e_v242 (by rw [he_v242]; exact empty_args) hinv144 h64 as ⟨v242, s145, hinv145, h_v242⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping he_v242 e_v242
          step as ⟨e_v243, he_v243⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s145 e_v243 (by rw [he_v243]; rfl) h_v242 h_a0 hinv145 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v243, s146, hinv146, h_v243⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping h_v242 he_v243 e_v243 v242
          store_step with ih.eo__24str_5fflatten s146 v243 _ hinv146 h64 (hG.rem hrem) h_v243 as ⟨v244, s147, hinv147, h_v244⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v241 dropping h_v243 v243
          step as ⟨e_v245, he_v245⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s147 e_v245 (by rw [he_v245]; rfl) h_v241 h_v244 hinv147 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v245, s148, hinv148, h_v245⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v241 h_v244 he_v245 e_v245 v241 v244
          store_step with Store.literal_boolean_spec s148 true hinv148 h64 as ⟨v246, s149, hinv149, h_v246⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping
          store_step with ih.eo__24re_5fflatten s149 v246 v2 _ _ hinv149 h64 (hG.rem hrem) h_v246 h_v2 as ⟨v247, s150, hinv150, h_v247⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping h_v246 v246
          step as ⟨e_v248, he_v248⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s150 e_v248 (by rw [he_v248]; exact empty_args) hinv150 h64 as ⟨v248, s151, hinv151, h_v248⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 dropping he_v248 e_v248
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s151 _ _ rfl hinv151 h64 as ⟨v249, s152, hinv152, h_v249⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 h_v248 dropping
          store_step with Store.apply_rep s152 v248 v249 _ _ hinv152 h64 h_v248 h_v249 (by ns_tac) (by ns_tac) as ⟨v250, s153, hinv153, h_v250⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v247 dropping h_v248 h_v249 v248 v249
          store_step with ih.eo__24re_5frev_5fmap_5frev s153 v247 v250 _ _ hinv153 h64 (hG.rem hrem) h_v247 h_v250 as ⟨v251, s154, hinv154, h_v251⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 dropping h_v247 h_v250 v247 v250
          step as ⟨e_v252, he_v252⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s154 e_v252 (by rw [he_v252]; exact empty_args) hinv154 h64 as ⟨v252, s155, hinv155, h_v252⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 dropping he_v252 e_v252
          step as ⟨e_v253, he_v253⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s155 e_v253 (by rw [he_v253]; exact empty_args) hinv155 h64 as ⟨v253, s156, hinv156, h_v253⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping he_v253 e_v253
          step as ⟨e_v254, he_v254⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s156 e_v254 (by rw [he_v254]; rfl) h_v253 h_a0 hinv156 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v254, s157, hinv157, h_v254⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping h_v253 he_v254 e_v254 v253
          store_step with ih.eo__24str_5fflatten s157 v254 _ hinv157 h64 (hG.rem hrem) h_v254 as ⟨v255, s158, hinv158, h_v255⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 h_v252 dropping h_v254 v254
          step as ⟨e_v256, he_v256⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s158 e_v256 (by rw [he_v256]; rfl) h_v252 h_v255 hinv158 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v256, s159, hinv159, h_v256⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v245 h_v251 dropping h_v252 h_v255 he_v256 e_v256 v252 v255
          store_step with ih.eo__24str_5fre_5fconsume_5frec s159 v245 v251 v256 _ _ _ hinv159 h64 (hG.rem hrem) h_v245 h_v251 h_v256 as ⟨v257, s160, hinv160, h_v257⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v245 h_v251 h_v256 v245 v251 v256
          store_step with ih.eo__24str_5fmembership_5fre s160 v257 _ hinv160 h64 (hG.rem hrem) h_v257 as ⟨v258, s161, hinv161, h_v258⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v257 v257
          step as ⟨e_v259, he_v259⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s161 e_v259 (by rw [he_v259]; exact empty_args) hinv161 h64 as ⟨v259, s162, hinv162, h_v259⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 dropping he_v259 e_v259
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s162 _ _ rfl hinv162 h64 as ⟨v260, s163, hinv163, h_v260⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 h_v259 dropping
          store_step with Store.apply_rep s163 v259 v260 _ _ hinv163 h64 h_v259 h_v260 (by ns_tac) (by ns_tac) as ⟨v261, s164, hinv164, h_v261⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 h_v258 dropping h_v259 h_v260 v259 v260
          step as ⟨e_v262, he_v262⟩
          store_step with Store.builtin_spec_eq s164 e_v262 (by rw [he_v262]; rfl) h_v258 h_v261 hinv164 h64 as ⟨v262, s165, hinv165, h_v262⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v258 h_v261 he_v262 e_v262 v258 v261
          step as ⟨e_v263, he_v263⟩
          store_step with Store.builtin_spec_not s165 e_v263 (by rw [he_v263]; rfl) h_v262 hinv165 h64 as ⟨v263, s166, hinv166, h_v263⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v240 dropping h_v262 he_v263 e_v263 v262
          step as ⟨e_v264, he_v264⟩
          store_step with Store.builtin_spec_and s166 e_v264 (by rw [he_v264]; rfl) h_v240 h_v263 hinv166 h64 as ⟨v264, s167, hinv167, h_v264⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v240 h_v263 he_v264 e_v264 v240 v263
          have h_ite_v289 := (show if_9_eo__24str_5fre_5fconsume s167 v264 v2 a0 ⦃ r s' => s'.Inv ∧ s167.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_9_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s167
            rcases Store.boolean_value_term h_v264 with ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩ | ⟨hx_265, hbv_265⟩
            · ite_branch hbv_265
              store_step with Store.literal_boolean_spec s167 true hinv167 h64 as ⟨v265, s168, hinv168, h_v265⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v264 v264
              store_step with ih.eo__24re_5fflatten s168 v265 v2 _ _ hinv168 h64 (hG.rem hrem) h_v265 h_v2 as ⟨v266, s169, hinv169, h_v266⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v265 v265
              step as ⟨e_v267, he_v267⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s169 e_v267 (by rw [he_v267]; exact empty_args) hinv169 h64 as ⟨v267, s170, hinv170, h_v267⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v266 dropping he_v267 e_v267
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v268, s171, hinv171, h_v268⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v266 h_v267 dropping
              store_step with Store.apply_rep s171 v267 v268 _ _ hinv171 h64 h_v267 h_v268 (by ns_tac) (by ns_tac) as ⟨v269, s172, hinv172, h_v269⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v266 dropping h_v267 h_v268 v267 v268
              store_step with ih.eo__24re_5frev_5fmap_5frev s172 v266 v269 _ _ hinv172 h64 (hG.rem hrem) h_v266 h_v269 as ⟨v270, s173, hinv173, h_v270⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v266 h_v269 v266 v269
              ite_done hinv173 hG with (eo_ite_true_rep _ hx_265 h_v270)
            · ite_branch hbv_265
              step as ⟨e_v271, he_v271⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s167 e_v271 (by rw [he_v271]; exact empty_args) hinv167 h64 as ⟨v271, s168, hinv168, h_v271⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v264 he_v271 e_v271 v264
              step as ⟨e_v272, he_v272⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s168 e_v272 (by rw [he_v272]; exact empty_args) hinv168 h64 as ⟨v272, s169, hinv169, h_v272⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v271 dropping he_v272 e_v272
              step as ⟨e_v273, he_v273⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s169 e_v273 (by rw [he_v273]; rfl) h_v272 h_a0 hinv169 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v273, s170, hinv170, h_v273⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v271 dropping h_v272 he_v273 e_v273 v272
              store_step with ih.eo__24str_5fflatten s170 v273 _ hinv170 h64 (hG.rem hrem) h_v273 as ⟨v274, s171, hinv171, h_v274⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v271 dropping h_v273 v273
              step as ⟨e_v275, he_v275⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s171 e_v275 (by rw [he_v275]; rfl) h_v271 h_v274 hinv171 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v275, s172, hinv172, h_v275⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v271 h_v274 he_v275 e_v275 v271 v274
              store_step with Store.literal_boolean_spec s172 true hinv172 h64 as ⟨v276, s173, hinv173, h_v276⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 dropping
              store_step with ih.eo__24re_5fflatten s173 v276 v2 _ _ hinv173 h64 (hG.rem hrem) h_v276 h_v2 as ⟨v277, s174, hinv174, h_v277⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 dropping h_v276 v276
              step as ⟨e_v278, he_v278⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s174 e_v278 (by rw [he_v278]; exact empty_args) hinv174 h64 as ⟨v278, s175, hinv175, h_v278⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v277 dropping he_v278 e_v278
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s175 _ _ rfl hinv175 h64 as ⟨v279, s176, hinv176, h_v279⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v277 h_v278 dropping
              store_step with Store.apply_rep s176 v278 v279 _ _ hinv176 h64 h_v278 h_v279 (by ns_tac) (by ns_tac) as ⟨v280, s177, hinv177, h_v280⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v277 dropping h_v278 h_v279 v278 v279
              store_step with ih.eo__24re_5frev_5fmap_5frev s177 v277 v280 _ _ hinv177 h64 (hG.rem hrem) h_v277 h_v280 as ⟨v281, s178, hinv178, h_v281⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 dropping h_v277 h_v280 v277 v280
              step as ⟨e_v282, he_v282⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s178 e_v282 (by rw [he_v282]; exact empty_args) hinv178 h64 as ⟨v282, s179, hinv179, h_v282⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v281 dropping he_v282 e_v282
              step as ⟨e_v283, he_v283⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s179 e_v283 (by rw [he_v283]; exact empty_args) hinv179 h64 as ⟨v283, s180, hinv180, h_v283⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v281 h_v282 dropping he_v283 e_v283
              step as ⟨e_v284, he_v284⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s180 e_v284 (by rw [he_v284]; rfl) h_v283 h_a0 hinv180 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v284, s181, hinv181, h_v284⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v281 h_v282 dropping h_v283 he_v284 e_v284 v283
              store_step with ih.eo__24str_5fflatten s181 v284 _ hinv181 h64 (hG.rem hrem) h_v284 as ⟨v285, s182, hinv182, h_v285⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v281 h_v282 dropping h_v284 v284
              step as ⟨e_v286, he_v286⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s182 e_v286 (by rw [he_v286]; rfl) h_v282 h_v285 hinv182 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v286, s183, hinv183, h_v286⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 h_v275 h_v281 dropping h_v282 h_v285 he_v286 e_v286 v282 v285
              store_step with ih.eo__24str_5fre_5fconsume_5frec s183 v275 v281 v286 _ _ _ hinv183 h64 (hG.rem hrem) h_v275 h_v281 h_v286 as ⟨v287, s184, hinv184, h_v287⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v275 h_v281 h_v286 v275 v281 v286
              store_step with ih.eo__24str_5fmembership_5fre s184 v287 _ hinv184 h64 (hG.rem hrem) h_v287 as ⟨v288, s185, hinv185, h_v288⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_v287 v287
              ite_done hinv185 hG with (eo_ite_false_rep _ hx_265 h_v288)
            · ite_branch hbv_265
              ite_stuck hinv167 hG with hx_265)
          store_step with h_ite_v289 as ⟨v289, s168, hinv168, h_v289⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v239 dropping h_ite_v289 h_v264 v264
          store_step with ih.eo__24re_5fflatten s168 v239 v289 _ _ hinv168 h64 (hG.rem hrem) h_v239 h_v289 as ⟨v290, s169, hinv169, h_v290⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping h_v239 h_v289 v239 v289
          step as ⟨e_v291, he_v291⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s169 e_v291 (by rw [he_v291]; exact empty_args) hinv169 h64 as ⟨v291, s170, hinv170, h_v291⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 dropping he_v291 e_v291
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v292, s171, hinv171, h_v292⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 h_v291 dropping
          store_step with Store.apply_rep s171 v291 v292 _ _ hinv171 h64 h_v291 h_v292 (by ns_tac) (by ns_tac) as ⟨v293, s172, hinv172, h_v293⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v290 dropping h_v291 h_v292 v291 v292
          store_step with ih.eo__24re_5frev_5fmap_5frev s172 v290 v293 _ _ hinv172 h64 (hG.rem hrem) h_v290 h_v293 as ⟨v294, s173, hinv173, h_v294⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 dropping h_v290 h_v293 v290 v293
          step as ⟨e_v295, he_v295⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s173 e_v295 (by rw [he_v295]; exact empty_args) hinv173 h64 as ⟨v295, s174, hinv174, h_v295⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 dropping he_v295 e_v295
          store_step with Store.literal_boolean_spec s174 true hinv174 h64 as ⟨v296, s175, hinv175, h_v296⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping
          step as ⟨e_v297, he_v297⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s175 e_v297 (by rw [he_v297]; exact empty_args) hinv175 h64 as ⟨v297, s176, hinv176, h_v297⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping he_v297 e_v297
          step as ⟨e_v298, he_v298⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s176 e_v298 (by rw [he_v298]; exact empty_args) hinv176 h64 as ⟨v298, s177, hinv177, h_v298⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping he_v298 e_v298
          step as ⟨e_v299, he_v299⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s177 e_v299 (by rw [he_v299]; rfl) h_v298 h_a0 hinv177 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v299, s178, hinv178, h_v299⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping h_v298 he_v299 e_v299 v298
          store_step with ih.eo__24str_5fflatten s178 v299 _ hinv178 h64 (hG.rem hrem) h_v299 as ⟨v300, s179, hinv179, h_v300⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v297 dropping h_v299 v299
          step as ⟨e_v301, he_v301⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s179 e_v301 (by rw [he_v301]; rfl) h_v297 h_v300 hinv179 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v301, s180, hinv180, h_v301⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v297 h_v300 he_v301 e_v301 v297 v300
          store_step with Store.literal_boolean_spec s180 true hinv180 h64 as ⟨v302, s181, hinv181, h_v302⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping
          store_step with ih.eo__24re_5fflatten s181 v302 v2 _ _ hinv181 h64 (hG.rem hrem) h_v302 h_v2 as ⟨v303, s182, hinv182, h_v303⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping h_v302 v302
          step as ⟨e_v304, he_v304⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s182 e_v304 (by rw [he_v304]; exact empty_args) hinv182 h64 as ⟨v304, s183, hinv183, h_v304⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 dropping he_v304 e_v304
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s183 _ _ rfl hinv183 h64 as ⟨v305, s184, hinv184, h_v305⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 h_v304 dropping
          store_step with Store.apply_rep s184 v304 v305 _ _ hinv184 h64 h_v304 h_v305 (by ns_tac) (by ns_tac) as ⟨v306, s185, hinv185, h_v306⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v303 dropping h_v304 h_v305 v304 v305
          store_step with ih.eo__24re_5frev_5fmap_5frev s185 v303 v306 _ _ hinv185 h64 (hG.rem hrem) h_v303 h_v306 as ⟨v307, s186, hinv186, h_v307⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 dropping h_v303 h_v306 v303 v306
          step as ⟨e_v308, he_v308⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s186 e_v308 (by rw [he_v308]; exact empty_args) hinv186 h64 as ⟨v308, s187, hinv187, h_v308⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 dropping he_v308 e_v308
          step as ⟨e_v309, he_v309⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s187 e_v309 (by rw [he_v309]; exact empty_args) hinv187 h64 as ⟨v309, s188, hinv188, h_v309⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping he_v309 e_v309
          step as ⟨e_v310, he_v310⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v310 (by rw [he_v310]; rfl) h_v309 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v310, s189, hinv189, h_v310⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping h_v309 he_v310 e_v310 v309
          store_step with ih.eo__24str_5fflatten s189 v310 _ hinv189 h64 (hG.rem hrem) h_v310 as ⟨v311, s190, hinv190, h_v311⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 h_v308 dropping h_v310 v310
          step as ⟨e_v312, he_v312⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v312 (by rw [he_v312]; rfl) h_v308 h_v311 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v312, s191, hinv191, h_v312⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v301 h_v307 dropping h_v308 h_v311 he_v312 e_v312 v308 v311
          store_step with ih.eo__24str_5fre_5fconsume_5frec s191 v301 v307 v312 _ _ _ hinv191 h64 (hG.rem hrem) h_v301 h_v307 h_v312 as ⟨v313, s192, hinv192, h_v313⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v301 h_v307 h_v312 v301 v307 v312
          store_step with ih.eo__24str_5fmembership_5fre s192 v313 _ hinv192 h64 (hG.rem hrem) h_v313 as ⟨v314, s193, hinv193, h_v314⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v313 v313
          step as ⟨e_v315, he_v315⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s193 e_v315 (by rw [he_v315]; exact empty_args) hinv193 h64 as ⟨v315, s194, hinv194, h_v315⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 dropping he_v315 e_v315
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s194 _ _ rfl hinv194 h64 as ⟨v316, s195, hinv195, h_v316⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 h_v315 dropping
          store_step with Store.apply_rep s195 v315 v316 _ _ hinv195 h64 h_v315 h_v316 (by ns_tac) (by ns_tac) as ⟨v317, s196, hinv196, h_v317⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 h_v314 dropping h_v315 h_v316 v315 v316
          step as ⟨e_v318, he_v318⟩
          store_step with Store.builtin_spec_eq s196 e_v318 (by rw [he_v318]; rfl) h_v314 h_v317 hinv196 h64 as ⟨v318, s197, hinv197, h_v318⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v314 h_v317 he_v318 e_v318 v314 v317
          step as ⟨e_v319, he_v319⟩
          store_step with Store.builtin_spec_not s197 e_v319 (by rw [he_v319]; rfl) h_v318 hinv197 h64 as ⟨v319, s198, hinv198, h_v319⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v296 dropping h_v318 he_v319 e_v319 v318
          step as ⟨e_v320, he_v320⟩
          store_step with Store.builtin_spec_and s198 e_v320 (by rw [he_v320]; rfl) h_v296 h_v319 hinv198 h64 as ⟨v320, s199, hinv199, h_v320⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v296 h_v319 he_v320 e_v320 v296 v319
          have h_ite_v344 := (show if_11_eo__24str_5fre_5fconsume s199 v320 a0 v2 ⦃ r s' => s'.Inv ∧ s199.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_11_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s199
            rcases Store.boolean_value_term h_v320 with ⟨hx_321, hbv_321⟩ | ⟨hx_321, hbv_321⟩ | ⟨hx_321, hbv_321⟩
            · ite_branch hbv_321
              step as ⟨e_v321, he_v321⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s199 e_v321 (by rw [he_v321]; exact empty_args) hinv199 h64 as ⟨v321, s200, hinv200, h_v321⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v320 he_v321 e_v321 v320
              step as ⟨e_v322, he_v322⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s200 e_v322 (by rw [he_v322]; exact empty_args) hinv200 h64 as ⟨v322, s201, hinv201, h_v322⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v321 dropping he_v322 e_v322
              step as ⟨e_v323, he_v323⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s201 e_v323 (by rw [he_v323]; rfl) h_v322 h_a0 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v323, s202, hinv202, h_v323⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v321 dropping h_v322 he_v323 e_v323 v322
              store_step with ih.eo__24str_5fflatten s202 v323 _ hinv202 h64 (hG.rem hrem) h_v323 as ⟨v324, s203, hinv203, h_v324⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v321 dropping h_v323 v323
              step as ⟨e_v325, he_v325⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s203 e_v325 (by rw [he_v325]; rfl) h_v321 h_v324 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v325, s204, hinv204, h_v325⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v321 h_v324 he_v325 e_v325 v321 v324
              ite_done hinv204 hG with (eo_ite_true_rep _ hx_321 h_v325)
            · ite_branch hbv_321
              step as ⟨e_v326, he_v326⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s199 e_v326 (by rw [he_v326]; exact empty_args) hinv199 h64 as ⟨v326, s200, hinv200, h_v326⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v320 he_v326 e_v326 v320
              step as ⟨e_v327, he_v327⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s200 e_v327 (by rw [he_v327]; exact empty_args) hinv200 h64 as ⟨v327, s201, hinv201, h_v327⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v326 dropping he_v327 e_v327
              step as ⟨e_v328, he_v328⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s201 e_v328 (by rw [he_v328]; rfl) h_v327 h_a0 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v328, s202, hinv202, h_v328⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v326 dropping h_v327 he_v328 e_v328 v327
              store_step with ih.eo__24str_5fflatten s202 v328 _ hinv202 h64 (hG.rem hrem) h_v328 as ⟨v329, s203, hinv203, h_v329⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v326 dropping h_v328 v328
              step as ⟨e_v330, he_v330⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s203 e_v330 (by rw [he_v330]; rfl) h_v326 h_v329 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v330, s204, hinv204, h_v330⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v326 h_v329 he_v330 e_v330 v326 v329
              store_step with Store.literal_boolean_spec s204 true hinv204 h64 as ⟨v331, s205, hinv205, h_v331⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 dropping
              store_step with ih.eo__24re_5fflatten s205 v331 v2 _ _ hinv205 h64 (hG.rem hrem) h_v331 h_v2 as ⟨v332, s206, hinv206, h_v332⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 dropping h_v331 v331
              step as ⟨e_v333, he_v333⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s206 e_v333 (by rw [he_v333]; exact empty_args) hinv206 h64 as ⟨v333, s207, hinv207, h_v333⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v332 dropping he_v333 e_v333
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s207 _ _ rfl hinv207 h64 as ⟨v334, s208, hinv208, h_v334⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v332 h_v333 dropping
              store_step with Store.apply_rep s208 v333 v334 _ _ hinv208 h64 h_v333 h_v334 (by ns_tac) (by ns_tac) as ⟨v335, s209, hinv209, h_v335⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v332 dropping h_v333 h_v334 v333 v334
              store_step with ih.eo__24re_5frev_5fmap_5frev s209 v332 v335 _ _ hinv209 h64 (hG.rem hrem) h_v332 h_v335 as ⟨v336, s210, hinv210, h_v336⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 dropping h_v332 h_v335 v332 v335
              step as ⟨e_v337, he_v337⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s210 e_v337 (by rw [he_v337]; exact empty_args) hinv210 h64 as ⟨v337, s211, hinv211, h_v337⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v336 dropping he_v337 e_v337
              step as ⟨e_v338, he_v338⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s211 e_v338 (by rw [he_v338]; exact empty_args) hinv211 h64 as ⟨v338, s212, hinv212, h_v338⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v336 h_v337 dropping he_v338 e_v338
              step as ⟨e_v339, he_v339⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s212 e_v339 (by rw [he_v339]; rfl) h_v338 h_a0 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v339, s213, hinv213, h_v339⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v336 h_v337 dropping h_v338 he_v339 e_v339 v338
              store_step with ih.eo__24str_5fflatten s213 v339 _ hinv213 h64 (hG.rem hrem) h_v339 as ⟨v340, s214, hinv214, h_v340⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v336 h_v337 dropping h_v339 v339
              step as ⟨e_v341, he_v341⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s214 e_v341 (by rw [he_v341]; rfl) h_v337 h_v340 hinv214 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v341, s215, hinv215, h_v341⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 h_v330 h_v336 dropping h_v337 h_v340 he_v341 e_v341 v337 v340
              store_step with ih.eo__24str_5fre_5fconsume_5frec s215 v330 v336 v341 _ _ _ hinv215 h64 (hG.rem hrem) h_v330 h_v336 h_v341 as ⟨v342, s216, hinv216, h_v342⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v330 h_v336 h_v341 v330 v336 v341
              store_step with ih.eo__24str_5fmembership_5fstr s216 v342 _ hinv216 h64 (hG.rem hrem) h_v342 as ⟨v343, s217, hinv217, h_v343⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_v342 v342
              ite_done hinv217 hG with (eo_ite_false_rep _ hx_321 h_v343)
            · ite_branch hbv_321
              ite_stuck hinv199 hG with hx_321)
          store_step with h_ite_v344 as ⟨v344, s200, hinv200, h_v344⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 h_v295 dropping h_ite_v344 h_v320 v320
          step as ⟨e_v345, he_v345⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s200 e_v345 (by rw [he_v345]; rfl) h_v295 h_v344 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v345, s201, hinv201, h_v345⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 h_v238 h_v294 dropping h_v295 h_v344 he_v345 e_v345 v295 v344
          store_step with ih.eo__24str_5fre_5fconsume_5frec s201 v238 v294 v345 _ _ _ hinv201 h64 (hG.rem hrem) h_v238 h_v294 h_v345 as ⟨v346, s202, hinv202, h_v346⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v238 h_v294 h_v345 v238 v294 v345
          store_step with ih.eo__24str_5fmembership_5fstr s202 v346 _ hinv202 h64 (hG.rem hrem) h_v346 as ⟨v347, s203, hinv203, h_v347⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v346 v346
          store_step with ih.eo__24str_5fcollect s203 v347 _ hinv203 h64 (hG.rem hrem) h_v347 as ⟨v348, s204, hinv204, h_v348⟩ growing hG carrying h_a0 h_v2 h_v186 h_v187 dropping h_v347 v347
          step as ⟨e_v349, he_v349⟩
          store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s204 e_v349 (by rw [he_v349]; rfl) h_v187 h_v348 hinv204 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v349, s205, hinv205, h_v349⟩ growing hG carrying h_a0 h_v2 h_v186 dropping h_v187 h_v348 he_v349 e_v349 v187 v348
          store_step with Store.apply_mk_rep s205 v186 v349 _ _ hinv205 h64 h_v186 h_v349 as ⟨v350, s206, hinv206, h_v350⟩ growing hG carrying h_a0 h_v2 dropping h_v186 h_v349 v186 v349
          step as ⟨e_v351, he_v351⟩
          store_step with CtorSpec.eo_re_2e_2b_2b.construct s206 e_v351 (by rw [he_v351]; exact empty_args) hinv206 h64 as ⟨v351, s207, hinv207, h_v351⟩ growing hG carrying h_a0 h_v2 h_v350 dropping he_v351 e_v351
          store_step with Store.literal_boolean_spec s207 true hinv207 h64 as ⟨v352, s208, hinv208, h_v352⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 dropping
          step as ⟨e_v353, he_v353⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s208 e_v353 (by rw [he_v353]; exact empty_args) hinv208 h64 as ⟨v353, s209, hinv209, h_v353⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping he_v353 e_v353
          store_step with Store.literal_boolean_spec s209 true hinv209 h64 as ⟨v354, s210, hinv210, h_v354⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping
          step as ⟨e_v355, he_v355⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s210 e_v355 (by rw [he_v355]; exact empty_args) hinv210 h64 as ⟨v355, s211, hinv211, h_v355⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping he_v355 e_v355
          step as ⟨e_v356, he_v356⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s211 e_v356 (by rw [he_v356]; exact empty_args) hinv211 h64 as ⟨v356, s212, hinv212, h_v356⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping he_v356 e_v356
          step as ⟨e_v357, he_v357⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s212 e_v357 (by rw [he_v357]; rfl) h_v356 h_a0 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v357, s213, hinv213, h_v357⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping h_v356 he_v357 e_v357 v356
          store_step with ih.eo__24str_5fflatten s213 v357 _ hinv213 h64 (hG.rem hrem) h_v357 as ⟨v358, s214, hinv214, h_v358⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v355 dropping h_v357 v357
          step as ⟨e_v359, he_v359⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s214 e_v359 (by rw [he_v359]; rfl) h_v355 h_v358 hinv214 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v359, s215, hinv215, h_v359⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v355 h_v358 he_v359 e_v359 v355 v358
          store_step with Store.literal_boolean_spec s215 true hinv215 h64 as ⟨v360, s216, hinv216, h_v360⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping
          store_step with ih.eo__24re_5fflatten s216 v360 v2 _ _ hinv216 h64 (hG.rem hrem) h_v360 h_v2 as ⟨v361, s217, hinv217, h_v361⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping h_v360 v360
          step as ⟨e_v362, he_v362⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s217 e_v362 (by rw [he_v362]; exact empty_args) hinv217 h64 as ⟨v362, s218, hinv218, h_v362⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 dropping he_v362 e_v362
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s218 _ _ rfl hinv218 h64 as ⟨v363, s219, hinv219, h_v363⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 h_v362 dropping
          store_step with Store.apply_rep s219 v362 v363 _ _ hinv219 h64 h_v362 h_v363 (by ns_tac) (by ns_tac) as ⟨v364, s220, hinv220, h_v364⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v361 dropping h_v362 h_v363 v362 v363
          store_step with ih.eo__24re_5frev_5fmap_5frev s220 v361 v364 _ _ hinv220 h64 (hG.rem hrem) h_v361 h_v364 as ⟨v365, s221, hinv221, h_v365⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 dropping h_v361 h_v364 v361 v364
          step as ⟨e_v366, he_v366⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s221 e_v366 (by rw [he_v366]; exact empty_args) hinv221 h64 as ⟨v366, s222, hinv222, h_v366⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 dropping he_v366 e_v366
          step as ⟨e_v367, he_v367⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s222 e_v367 (by rw [he_v367]; exact empty_args) hinv222 h64 as ⟨v367, s223, hinv223, h_v367⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping he_v367 e_v367
          step as ⟨e_v368, he_v368⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v368 (by rw [he_v368]; rfl) h_v367 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v368, s224, hinv224, h_v368⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping h_v367 he_v368 e_v368 v367
          store_step with ih.eo__24str_5fflatten s224 v368 _ hinv224 h64 (hG.rem hrem) h_v368 as ⟨v369, s225, hinv225, h_v369⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 h_v366 dropping h_v368 v368
          step as ⟨e_v370, he_v370⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v370 (by rw [he_v370]; rfl) h_v366 h_v369 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v370, s226, hinv226, h_v370⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v359 h_v365 dropping h_v366 h_v369 he_v370 e_v370 v366 v369
          store_step with ih.eo__24str_5fre_5fconsume_5frec s226 v359 v365 v370 _ _ _ hinv226 h64 (hG.rem hrem) h_v359 h_v365 h_v370 as ⟨v371, s227, hinv227, h_v371⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v359 h_v365 h_v370 v359 v365 v370
          store_step with ih.eo__24str_5fmembership_5fre s227 v371 _ hinv227 h64 (hG.rem hrem) h_v371 as ⟨v372, s228, hinv228, h_v372⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v371 v371
          step as ⟨e_v373, he_v373⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s228 e_v373 (by rw [he_v373]; exact empty_args) hinv228 h64 as ⟨v373, s229, hinv229, h_v373⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 dropping he_v373 e_v373
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s229 _ _ rfl hinv229 h64 as ⟨v374, s230, hinv230, h_v374⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 h_v373 dropping
          store_step with Store.apply_rep s230 v373 v374 _ _ hinv230 h64 h_v373 h_v374 (by ns_tac) (by ns_tac) as ⟨v375, s231, hinv231, h_v375⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 h_v372 dropping h_v373 h_v374 v373 v374
          step as ⟨e_v376, he_v376⟩
          store_step with Store.builtin_spec_eq s231 e_v376 (by rw [he_v376]; rfl) h_v372 h_v375 hinv231 h64 as ⟨v376, s232, hinv232, h_v376⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v372 h_v375 he_v376 e_v376 v372 v375
          step as ⟨e_v377, he_v377⟩
          store_step with Store.builtin_spec_not s232 e_v377 (by rw [he_v377]; rfl) h_v376 hinv232 h64 as ⟨v377, s233, hinv233, h_v377⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v354 dropping h_v376 he_v377 e_v377 v376
          step as ⟨e_v378, he_v378⟩
          store_step with Store.builtin_spec_and s233 e_v378 (by rw [he_v378]; rfl) h_v354 h_v377 hinv233 h64 as ⟨v378, s234, hinv234, h_v378⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v354 h_v377 he_v378 e_v378 v354 v377
          have h_ite_v402 := (show if_13_eo__24str_5fre_5fconsume s234 v378 a0 v2 ⦃ r s' => s'.Inv ∧ s234.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_13_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s234
            rcases Store.boolean_value_term h_v378 with ⟨hx_379, hbv_379⟩ | ⟨hx_379, hbv_379⟩ | ⟨hx_379, hbv_379⟩
            · ite_branch hbv_379
              step as ⟨e_v379, he_v379⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s234 e_v379 (by rw [he_v379]; exact empty_args) hinv234 h64 as ⟨v379, s235, hinv235, h_v379⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v378 he_v379 e_v379 v378
              step as ⟨e_v380, he_v380⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s235 e_v380 (by rw [he_v380]; exact empty_args) hinv235 h64 as ⟨v380, s236, hinv236, h_v380⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v379 dropping he_v380 e_v380
              step as ⟨e_v381, he_v381⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s236 e_v381 (by rw [he_v381]; rfl) h_v380 h_a0 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v381, s237, hinv237, h_v381⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v379 dropping h_v380 he_v381 e_v381 v380
              store_step with ih.eo__24str_5fflatten s237 v381 _ hinv237 h64 (hG.rem hrem) h_v381 as ⟨v382, s238, hinv238, h_v382⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v379 dropping h_v381 v381
              step as ⟨e_v383, he_v383⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s238 e_v383 (by rw [he_v383]; rfl) h_v379 h_v382 hinv238 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v383, s239, hinv239, h_v383⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v379 h_v382 he_v383 e_v383 v379 v382
              ite_done hinv239 hG with (eo_ite_true_rep _ hx_379 h_v383)
            · ite_branch hbv_379
              step as ⟨e_v384, he_v384⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s234 e_v384 (by rw [he_v384]; exact empty_args) hinv234 h64 as ⟨v384, s235, hinv235, h_v384⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v378 he_v384 e_v384 v378
              step as ⟨e_v385, he_v385⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s235 e_v385 (by rw [he_v385]; exact empty_args) hinv235 h64 as ⟨v385, s236, hinv236, h_v385⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v384 dropping he_v385 e_v385
              step as ⟨e_v386, he_v386⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s236 e_v386 (by rw [he_v386]; rfl) h_v385 h_a0 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v386, s237, hinv237, h_v386⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v384 dropping h_v385 he_v386 e_v386 v385
              store_step with ih.eo__24str_5fflatten s237 v386 _ hinv237 h64 (hG.rem hrem) h_v386 as ⟨v387, s238, hinv238, h_v387⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v384 dropping h_v386 v386
              step as ⟨e_v388, he_v388⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s238 e_v388 (by rw [he_v388]; rfl) h_v384 h_v387 hinv238 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v388, s239, hinv239, h_v388⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v384 h_v387 he_v388 e_v388 v384 v387
              store_step with Store.literal_boolean_spec s239 true hinv239 h64 as ⟨v389, s240, hinv240, h_v389⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 dropping
              store_step with ih.eo__24re_5fflatten s240 v389 v2 _ _ hinv240 h64 (hG.rem hrem) h_v389 h_v2 as ⟨v390, s241, hinv241, h_v390⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 dropping h_v389 v389
              step as ⟨e_v391, he_v391⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s241 e_v391 (by rw [he_v391]; exact empty_args) hinv241 h64 as ⟨v391, s242, hinv242, h_v391⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v390 dropping he_v391 e_v391
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s242 _ _ rfl hinv242 h64 as ⟨v392, s243, hinv243, h_v392⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v390 h_v391 dropping
              store_step with Store.apply_rep s243 v391 v392 _ _ hinv243 h64 h_v391 h_v392 (by ns_tac) (by ns_tac) as ⟨v393, s244, hinv244, h_v393⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v390 dropping h_v391 h_v392 v391 v392
              store_step with ih.eo__24re_5frev_5fmap_5frev s244 v390 v393 _ _ hinv244 h64 (hG.rem hrem) h_v390 h_v393 as ⟨v394, s245, hinv245, h_v394⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 dropping h_v390 h_v393 v390 v393
              step as ⟨e_v395, he_v395⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s245 e_v395 (by rw [he_v395]; exact empty_args) hinv245 h64 as ⟨v395, s246, hinv246, h_v395⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v394 dropping he_v395 e_v395
              step as ⟨e_v396, he_v396⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s246 e_v396 (by rw [he_v396]; exact empty_args) hinv246 h64 as ⟨v396, s247, hinv247, h_v396⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v394 h_v395 dropping he_v396 e_v396
              step as ⟨e_v397, he_v397⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s247 e_v397 (by rw [he_v397]; rfl) h_v396 h_a0 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v397, s248, hinv248, h_v397⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v394 h_v395 dropping h_v396 he_v397 e_v397 v396
              store_step with ih.eo__24str_5fflatten s248 v397 _ hinv248 h64 (hG.rem hrem) h_v397 as ⟨v398, s249, hinv249, h_v398⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v394 h_v395 dropping h_v397 v397
              step as ⟨e_v399, he_v399⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s249 e_v399 (by rw [he_v399]; rfl) h_v395 h_v398 hinv249 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v399, s250, hinv250, h_v399⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 h_v388 h_v394 dropping h_v395 h_v398 he_v399 e_v399 v395 v398
              store_step with ih.eo__24str_5fre_5fconsume_5frec s250 v388 v394 v399 _ _ _ hinv250 h64 (hG.rem hrem) h_v388 h_v394 h_v399 as ⟨v400, s251, hinv251, h_v400⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v388 h_v394 h_v399 v388 v394 v399
              store_step with ih.eo__24str_5fmembership_5fstr s251 v400 _ hinv251 h64 (hG.rem hrem) h_v400 as ⟨v401, s252, hinv252, h_v401⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_v400 v400
              ite_done hinv252 hG with (eo_ite_false_rep _ hx_379 h_v401)
            · ite_branch hbv_379
              ite_stuck hinv234 hG with hx_379)
          store_step with h_ite_v402 as ⟨v402, s235, hinv235, h_v402⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v353 dropping h_ite_v402 h_v378 v378
          step as ⟨e_v403, he_v403⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s235 e_v403 (by rw [he_v403]; rfl) h_v353 h_v402 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v403, s236, hinv236, h_v403⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping h_v353 h_v402 he_v403 e_v403 v353 v402
          store_step with Store.literal_boolean_spec s236 true hinv236 h64 as ⟨v404, s237, hinv237, h_v404⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping
          store_step with Store.literal_boolean_spec s237 true hinv237 h64 as ⟨v405, s238, hinv238, h_v405⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping
          step as ⟨e_v406, he_v406⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s238 e_v406 (by rw [he_v406]; exact empty_args) hinv238 h64 as ⟨v406, s239, hinv239, h_v406⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping he_v406 e_v406
          step as ⟨e_v407, he_v407⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s239 e_v407 (by rw [he_v407]; exact empty_args) hinv239 h64 as ⟨v407, s240, hinv240, h_v407⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping he_v407 e_v407
          step as ⟨e_v408, he_v408⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s240 e_v408 (by rw [he_v408]; rfl) h_v407 h_a0 hinv240 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v408, s241, hinv241, h_v408⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping h_v407 he_v408 e_v408 v407
          store_step with ih.eo__24str_5fflatten s241 v408 _ hinv241 h64 (hG.rem hrem) h_v408 as ⟨v409, s242, hinv242, h_v409⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v406 dropping h_v408 v408
          step as ⟨e_v410, he_v410⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s242 e_v410 (by rw [he_v410]; rfl) h_v406 h_v409 hinv242 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v410, s243, hinv243, h_v410⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v406 h_v409 he_v410 e_v410 v406 v409
          store_step with Store.literal_boolean_spec s243 true hinv243 h64 as ⟨v411, s244, hinv244, h_v411⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping
          store_step with ih.eo__24re_5fflatten s244 v411 v2 _ _ hinv244 h64 (hG.rem hrem) h_v411 h_v2 as ⟨v412, s245, hinv245, h_v412⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping h_v411 v411
          step as ⟨e_v413, he_v413⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s245 e_v413 (by rw [he_v413]; exact empty_args) hinv245 h64 as ⟨v413, s246, hinv246, h_v413⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 dropping he_v413 e_v413
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s246 _ _ rfl hinv246 h64 as ⟨v414, s247, hinv247, h_v414⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 h_v413 dropping
          store_step with Store.apply_rep s247 v413 v414 _ _ hinv247 h64 h_v413 h_v414 (by ns_tac) (by ns_tac) as ⟨v415, s248, hinv248, h_v415⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v412 dropping h_v413 h_v414 v413 v414
          store_step with ih.eo__24re_5frev_5fmap_5frev s248 v412 v415 _ _ hinv248 h64 (hG.rem hrem) h_v412 h_v415 as ⟨v416, s249, hinv249, h_v416⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 dropping h_v412 h_v415 v412 v415
          step as ⟨e_v417, he_v417⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s249 e_v417 (by rw [he_v417]; exact empty_args) hinv249 h64 as ⟨v417, s250, hinv250, h_v417⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 dropping he_v417 e_v417
          step as ⟨e_v418, he_v418⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s250 e_v418 (by rw [he_v418]; exact empty_args) hinv250 h64 as ⟨v418, s251, hinv251, h_v418⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping he_v418 e_v418
          step as ⟨e_v419, he_v419⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s251 e_v419 (by rw [he_v419]; rfl) h_v418 h_a0 hinv251 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v419, s252, hinv252, h_v419⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping h_v418 he_v419 e_v419 v418
          store_step with ih.eo__24str_5fflatten s252 v419 _ hinv252 h64 (hG.rem hrem) h_v419 as ⟨v420, s253, hinv253, h_v420⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 h_v417 dropping h_v419 v419
          step as ⟨e_v421, he_v421⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s253 e_v421 (by rw [he_v421]; rfl) h_v417 h_v420 hinv253 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v421, s254, hinv254, h_v421⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v410 h_v416 dropping h_v417 h_v420 he_v421 e_v421 v417 v420
          store_step with ih.eo__24str_5fre_5fconsume_5frec s254 v410 v416 v421 _ _ _ hinv254 h64 (hG.rem hrem) h_v410 h_v416 h_v421 as ⟨v422, s255, hinv255, h_v422⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v410 h_v416 h_v421 v410 v416 v421
          store_step with ih.eo__24str_5fmembership_5fre s255 v422 _ hinv255 h64 (hG.rem hrem) h_v422 as ⟨v423, s256, hinv256, h_v423⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v422 v422
          step as ⟨e_v424, he_v424⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s256 e_v424 (by rw [he_v424]; exact empty_args) hinv256 h64 as ⟨v424, s257, hinv257, h_v424⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 dropping he_v424 e_v424
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s257 _ _ rfl hinv257 h64 as ⟨v425, s258, hinv258, h_v425⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 h_v424 dropping
          store_step with Store.apply_rep s258 v424 v425 _ _ hinv258 h64 h_v424 h_v425 (by ns_tac) (by ns_tac) as ⟨v426, s259, hinv259, h_v426⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 h_v423 dropping h_v424 h_v425 v424 v425
          step as ⟨e_v427, he_v427⟩
          store_step with Store.builtin_spec_eq s259 e_v427 (by rw [he_v427]; rfl) h_v423 h_v426 hinv259 h64 as ⟨v427, s260, hinv260, h_v427⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v423 h_v426 he_v427 e_v427 v423 v426
          step as ⟨e_v428, he_v428⟩
          store_step with Store.builtin_spec_not s260 e_v428 (by rw [he_v428]; rfl) h_v427 hinv260 h64 as ⟨v428, s261, hinv261, h_v428⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v405 dropping h_v427 he_v428 e_v428 v427
          step as ⟨e_v429, he_v429⟩
          store_step with Store.builtin_spec_and s261 e_v429 (by rw [he_v429]; rfl) h_v405 h_v428 hinv261 h64 as ⟨v429, s262, hinv262, h_v429⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v405 h_v428 he_v429 e_v429 v405 v428
          have h_ite_v454 := (show if_15_eo__24str_5fre_5fconsume s262 v429 v2 a0 ⦃ r s' => s'.Inv ∧ s262.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_15_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s262
            rcases Store.boolean_value_term h_v429 with ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩ | ⟨hx_430, hbv_430⟩
            · ite_branch hbv_430
              store_step with Store.literal_boolean_spec s262 true hinv262 h64 as ⟨v430, s263, hinv263, h_v430⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v429 v429
              store_step with ih.eo__24re_5fflatten s263 v430 v2 _ _ hinv263 h64 (hG.rem hrem) h_v430 h_v2 as ⟨v431, s264, hinv264, h_v431⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v430 v430
              step as ⟨e_v432, he_v432⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s264 e_v432 (by rw [he_v432]; exact empty_args) hinv264 h64 as ⟨v432, s265, hinv265, h_v432⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v431 dropping he_v432 e_v432
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v433, s266, hinv266, h_v433⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v431 h_v432 dropping
              store_step with Store.apply_rep s266 v432 v433 _ _ hinv266 h64 h_v432 h_v433 (by ns_tac) (by ns_tac) as ⟨v434, s267, hinv267, h_v434⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v431 dropping h_v432 h_v433 v432 v433
              store_step with ih.eo__24re_5frev_5fmap_5frev s267 v431 v434 _ _ hinv267 h64 (hG.rem hrem) h_v431 h_v434 as ⟨v435, s268, hinv268, h_v435⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v431 h_v434 v431 v434
              ite_done hinv268 hG with (eo_ite_true_rep _ hx_430 h_v435)
            · ite_branch hbv_430
              step as ⟨e_v436, he_v436⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s262 e_v436 (by rw [he_v436]; exact empty_args) hinv262 h64 as ⟨v436, s263, hinv263, h_v436⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v429 he_v436 e_v436 v429
              step as ⟨e_v437, he_v437⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s263 e_v437 (by rw [he_v437]; exact empty_args) hinv263 h64 as ⟨v437, s264, hinv264, h_v437⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v436 dropping he_v437 e_v437
              step as ⟨e_v438, he_v438⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s264 e_v438 (by rw [he_v438]; rfl) h_v437 h_a0 hinv264 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v438, s265, hinv265, h_v438⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v436 dropping h_v437 he_v438 e_v438 v437
              store_step with ih.eo__24str_5fflatten s265 v438 _ hinv265 h64 (hG.rem hrem) h_v438 as ⟨v439, s266, hinv266, h_v439⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v436 dropping h_v438 v438
              step as ⟨e_v440, he_v440⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s266 e_v440 (by rw [he_v440]; rfl) h_v436 h_v439 hinv266 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v440, s267, hinv267, h_v440⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v436 h_v439 he_v440 e_v440 v436 v439
              store_step with Store.literal_boolean_spec s267 true hinv267 h64 as ⟨v441, s268, hinv268, h_v441⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 dropping
              store_step with ih.eo__24re_5fflatten s268 v441 v2 _ _ hinv268 h64 (hG.rem hrem) h_v441 h_v2 as ⟨v442, s269, hinv269, h_v442⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 dropping h_v441 v441
              step as ⟨e_v443, he_v443⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s269 e_v443 (by rw [he_v443]; exact empty_args) hinv269 h64 as ⟨v443, s270, hinv270, h_v443⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v442 dropping he_v443 e_v443
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s270 _ _ rfl hinv270 h64 as ⟨v444, s271, hinv271, h_v444⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v442 h_v443 dropping
              store_step with Store.apply_rep s271 v443 v444 _ _ hinv271 h64 h_v443 h_v444 (by ns_tac) (by ns_tac) as ⟨v445, s272, hinv272, h_v445⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v442 dropping h_v443 h_v444 v443 v444
              store_step with ih.eo__24re_5frev_5fmap_5frev s272 v442 v445 _ _ hinv272 h64 (hG.rem hrem) h_v442 h_v445 as ⟨v446, s273, hinv273, h_v446⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 dropping h_v442 h_v445 v442 v445
              step as ⟨e_v447, he_v447⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s273 e_v447 (by rw [he_v447]; exact empty_args) hinv273 h64 as ⟨v447, s274, hinv274, h_v447⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v446 dropping he_v447 e_v447
              step as ⟨e_v448, he_v448⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s274 e_v448 (by rw [he_v448]; exact empty_args) hinv274 h64 as ⟨v448, s275, hinv275, h_v448⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v446 h_v447 dropping he_v448 e_v448
              step as ⟨e_v449, he_v449⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s275 e_v449 (by rw [he_v449]; rfl) h_v448 h_a0 hinv275 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v449, s276, hinv276, h_v449⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v446 h_v447 dropping h_v448 he_v449 e_v449 v448
              store_step with ih.eo__24str_5fflatten s276 v449 _ hinv276 h64 (hG.rem hrem) h_v449 as ⟨v450, s277, hinv277, h_v450⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v446 h_v447 dropping h_v449 v449
              step as ⟨e_v451, he_v451⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s277 e_v451 (by rw [he_v451]; rfl) h_v447 h_v450 hinv277 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v451, s278, hinv278, h_v451⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 h_v440 h_v446 dropping h_v447 h_v450 he_v451 e_v451 v447 v450
              store_step with ih.eo__24str_5fre_5fconsume_5frec s278 v440 v446 v451 _ _ _ hinv278 h64 (hG.rem hrem) h_v440 h_v446 h_v451 as ⟨v452, s279, hinv279, h_v452⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v440 h_v446 h_v451 v440 v446 v451
              store_step with ih.eo__24str_5fmembership_5fre s279 v452 _ hinv279 h64 (hG.rem hrem) h_v452 as ⟨v453, s280, hinv280, h_v453⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_v452 v452
              ite_done hinv280 hG with (eo_ite_false_rep _ hx_430 h_v453)
            · ite_branch hbv_430
              ite_stuck hinv262 hG with hx_430)
          store_step with h_ite_v454 as ⟨v454, s263, hinv263, h_v454⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v404 dropping h_ite_v454 h_v429 v429
          store_step with ih.eo__24re_5fflatten s263 v404 v454 _ _ hinv263 h64 (hG.rem hrem) h_v404 h_v454 as ⟨v455, s264, hinv264, h_v455⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping h_v404 h_v454 v404 v454
          step as ⟨e_v456, he_v456⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s264 e_v456 (by rw [he_v456]; exact empty_args) hinv264 h64 as ⟨v456, s265, hinv265, h_v456⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 dropping he_v456 e_v456
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v457, s266, hinv266, h_v457⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 h_v456 dropping
          store_step with Store.apply_rep s266 v456 v457 _ _ hinv266 h64 h_v456 h_v457 (by ns_tac) (by ns_tac) as ⟨v458, s267, hinv267, h_v458⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v455 dropping h_v456 h_v457 v456 v457
          store_step with ih.eo__24re_5frev_5fmap_5frev s267 v455 v458 _ _ hinv267 h64 (hG.rem hrem) h_v455 h_v458 as ⟨v459, s268, hinv268, h_v459⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 dropping h_v455 h_v458 v455 v458
          step as ⟨e_v460, he_v460⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s268 e_v460 (by rw [he_v460]; exact empty_args) hinv268 h64 as ⟨v460, s269, hinv269, h_v460⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 dropping he_v460 e_v460
          store_step with Store.literal_boolean_spec s269 true hinv269 h64 as ⟨v461, s270, hinv270, h_v461⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping
          step as ⟨e_v462, he_v462⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s270 e_v462 (by rw [he_v462]; exact empty_args) hinv270 h64 as ⟨v462, s271, hinv271, h_v462⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping he_v462 e_v462
          step as ⟨e_v463, he_v463⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s271 e_v463 (by rw [he_v463]; exact empty_args) hinv271 h64 as ⟨v463, s272, hinv272, h_v463⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping he_v463 e_v463
          step as ⟨e_v464, he_v464⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s272 e_v464 (by rw [he_v464]; rfl) h_v463 h_a0 hinv272 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v464, s273, hinv273, h_v464⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping h_v463 he_v464 e_v464 v463
          store_step with ih.eo__24str_5fflatten s273 v464 _ hinv273 h64 (hG.rem hrem) h_v464 as ⟨v465, s274, hinv274, h_v465⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v462 dropping h_v464 v464
          step as ⟨e_v466, he_v466⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s274 e_v466 (by rw [he_v466]; rfl) h_v462 h_v465 hinv274 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v466, s275, hinv275, h_v466⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v462 h_v465 he_v466 e_v466 v462 v465
          store_step with Store.literal_boolean_spec s275 true hinv275 h64 as ⟨v467, s276, hinv276, h_v467⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping
          store_step with ih.eo__24re_5fflatten s276 v467 v2 _ _ hinv276 h64 (hG.rem hrem) h_v467 h_v2 as ⟨v468, s277, hinv277, h_v468⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping h_v467 v467
          step as ⟨e_v469, he_v469⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s277 e_v469 (by rw [he_v469]; exact empty_args) hinv277 h64 as ⟨v469, s278, hinv278, h_v469⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 dropping he_v469 e_v469
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s278 _ _ rfl hinv278 h64 as ⟨v470, s279, hinv279, h_v470⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 h_v469 dropping
          store_step with Store.apply_rep s279 v469 v470 _ _ hinv279 h64 h_v469 h_v470 (by ns_tac) (by ns_tac) as ⟨v471, s280, hinv280, h_v471⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v468 dropping h_v469 h_v470 v469 v470
          store_step with ih.eo__24re_5frev_5fmap_5frev s280 v468 v471 _ _ hinv280 h64 (hG.rem hrem) h_v468 h_v471 as ⟨v472, s281, hinv281, h_v472⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 dropping h_v468 h_v471 v468 v471
          step as ⟨e_v473, he_v473⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s281 e_v473 (by rw [he_v473]; exact empty_args) hinv281 h64 as ⟨v473, s282, hinv282, h_v473⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 dropping he_v473 e_v473
          step as ⟨e_v474, he_v474⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s282 e_v474 (by rw [he_v474]; exact empty_args) hinv282 h64 as ⟨v474, s283, hinv283, h_v474⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping he_v474 e_v474
          step as ⟨e_v475, he_v475⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v475 (by rw [he_v475]; rfl) h_v474 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v475, s284, hinv284, h_v475⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping h_v474 he_v475 e_v475 v474
          store_step with ih.eo__24str_5fflatten s284 v475 _ hinv284 h64 (hG.rem hrem) h_v475 as ⟨v476, s285, hinv285, h_v476⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 h_v473 dropping h_v475 v475
          step as ⟨e_v477, he_v477⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v477 (by rw [he_v477]; rfl) h_v473 h_v476 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v477, s286, hinv286, h_v477⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v466 h_v472 dropping h_v473 h_v476 he_v477 e_v477 v473 v476
          store_step with ih.eo__24str_5fre_5fconsume_5frec s286 v466 v472 v477 _ _ _ hinv286 h64 (hG.rem hrem) h_v466 h_v472 h_v477 as ⟨v478, s287, hinv287, h_v478⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v466 h_v472 h_v477 v466 v472 v477
          store_step with ih.eo__24str_5fmembership_5fre s287 v478 _ hinv287 h64 (hG.rem hrem) h_v478 as ⟨v479, s288, hinv288, h_v479⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v478 v478
          step as ⟨e_v480, he_v480⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s288 e_v480 (by rw [he_v480]; exact empty_args) hinv288 h64 as ⟨v480, s289, hinv289, h_v480⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 dropping he_v480 e_v480
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s289 _ _ rfl hinv289 h64 as ⟨v481, s290, hinv290, h_v481⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 h_v480 dropping
          store_step with Store.apply_rep s290 v480 v481 _ _ hinv290 h64 h_v480 h_v481 (by ns_tac) (by ns_tac) as ⟨v482, s291, hinv291, h_v482⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 h_v479 dropping h_v480 h_v481 v480 v481
          step as ⟨e_v483, he_v483⟩
          store_step with Store.builtin_spec_eq s291 e_v483 (by rw [he_v483]; rfl) h_v479 h_v482 hinv291 h64 as ⟨v483, s292, hinv292, h_v483⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v479 h_v482 he_v483 e_v483 v479 v482
          step as ⟨e_v484, he_v484⟩
          store_step with Store.builtin_spec_not s292 e_v484 (by rw [he_v484]; rfl) h_v483 hinv292 h64 as ⟨v484, s293, hinv293, h_v484⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v461 dropping h_v483 he_v484 e_v484 v483
          step as ⟨e_v485, he_v485⟩
          store_step with Store.builtin_spec_and s293 e_v485 (by rw [he_v485]; rfl) h_v461 h_v484 hinv293 h64 as ⟨v485, s294, hinv294, h_v485⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v461 h_v484 he_v485 e_v485 v461 v484
          have h_ite_v509 := (show if_17_eo__24str_5fre_5fconsume s294 v485 a0 v2 ⦃ r s' => s'.Inv ∧ s294.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_17_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s294
            rcases Store.boolean_value_term h_v485 with ⟨hx_486, hbv_486⟩ | ⟨hx_486, hbv_486⟩ | ⟨hx_486, hbv_486⟩
            · ite_branch hbv_486
              step as ⟨e_v486, he_v486⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s294 e_v486 (by rw [he_v486]; exact empty_args) hinv294 h64 as ⟨v486, s295, hinv295, h_v486⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v485 he_v486 e_v486 v485
              step as ⟨e_v487, he_v487⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s295 e_v487 (by rw [he_v487]; exact empty_args) hinv295 h64 as ⟨v487, s296, hinv296, h_v487⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v486 dropping he_v487 e_v487
              step as ⟨e_v488, he_v488⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s296 e_v488 (by rw [he_v488]; rfl) h_v487 h_a0 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v488, s297, hinv297, h_v488⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v486 dropping h_v487 he_v488 e_v488 v487
              store_step with ih.eo__24str_5fflatten s297 v488 _ hinv297 h64 (hG.rem hrem) h_v488 as ⟨v489, s298, hinv298, h_v489⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v486 dropping h_v488 v488
              step as ⟨e_v490, he_v490⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s298 e_v490 (by rw [he_v490]; rfl) h_v486 h_v489 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v490, s299, hinv299, h_v490⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v486 h_v489 he_v490 e_v490 v486 v489
              ite_done hinv299 hG with (eo_ite_true_rep _ hx_486 h_v490)
            · ite_branch hbv_486
              step as ⟨e_v491, he_v491⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s294 e_v491 (by rw [he_v491]; exact empty_args) hinv294 h64 as ⟨v491, s295, hinv295, h_v491⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v485 he_v491 e_v491 v485
              step as ⟨e_v492, he_v492⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s295 e_v492 (by rw [he_v492]; exact empty_args) hinv295 h64 as ⟨v492, s296, hinv296, h_v492⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v491 dropping he_v492 e_v492
              step as ⟨e_v493, he_v493⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s296 e_v493 (by rw [he_v493]; rfl) h_v492 h_a0 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v493, s297, hinv297, h_v493⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v491 dropping h_v492 he_v493 e_v493 v492
              store_step with ih.eo__24str_5fflatten s297 v493 _ hinv297 h64 (hG.rem hrem) h_v493 as ⟨v494, s298, hinv298, h_v494⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v491 dropping h_v493 v493
              step as ⟨e_v495, he_v495⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s298 e_v495 (by rw [he_v495]; rfl) h_v491 h_v494 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v495, s299, hinv299, h_v495⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v491 h_v494 he_v495 e_v495 v491 v494
              store_step with Store.literal_boolean_spec s299 true hinv299 h64 as ⟨v496, s300, hinv300, h_v496⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 dropping
              store_step with ih.eo__24re_5fflatten s300 v496 v2 _ _ hinv300 h64 (hG.rem hrem) h_v496 h_v2 as ⟨v497, s301, hinv301, h_v497⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 dropping h_v496 v496
              step as ⟨e_v498, he_v498⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s301 e_v498 (by rw [he_v498]; exact empty_args) hinv301 h64 as ⟨v498, s302, hinv302, h_v498⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v497 dropping he_v498 e_v498
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s302 _ _ rfl hinv302 h64 as ⟨v499, s303, hinv303, h_v499⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v497 h_v498 dropping
              store_step with Store.apply_rep s303 v498 v499 _ _ hinv303 h64 h_v498 h_v499 (by ns_tac) (by ns_tac) as ⟨v500, s304, hinv304, h_v500⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v497 dropping h_v498 h_v499 v498 v499
              store_step with ih.eo__24re_5frev_5fmap_5frev s304 v497 v500 _ _ hinv304 h64 (hG.rem hrem) h_v497 h_v500 as ⟨v501, s305, hinv305, h_v501⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 dropping h_v497 h_v500 v497 v500
              step as ⟨e_v502, he_v502⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s305 e_v502 (by rw [he_v502]; exact empty_args) hinv305 h64 as ⟨v502, s306, hinv306, h_v502⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v501 dropping he_v502 e_v502
              step as ⟨e_v503, he_v503⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s306 e_v503 (by rw [he_v503]; exact empty_args) hinv306 h64 as ⟨v503, s307, hinv307, h_v503⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v501 h_v502 dropping he_v503 e_v503
              step as ⟨e_v504, he_v504⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s307 e_v504 (by rw [he_v504]; rfl) h_v503 h_a0 hinv307 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v504, s308, hinv308, h_v504⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v501 h_v502 dropping h_v503 he_v504 e_v504 v503
              store_step with ih.eo__24str_5fflatten s308 v504 _ hinv308 h64 (hG.rem hrem) h_v504 as ⟨v505, s309, hinv309, h_v505⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v501 h_v502 dropping h_v504 v504
              step as ⟨e_v506, he_v506⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s309 e_v506 (by rw [he_v506]; rfl) h_v502 h_v505 hinv309 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v506, s310, hinv310, h_v506⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 h_v495 h_v501 dropping h_v502 h_v505 he_v506 e_v506 v502 v505
              store_step with ih.eo__24str_5fre_5fconsume_5frec s310 v495 v501 v506 _ _ _ hinv310 h64 (hG.rem hrem) h_v495 h_v501 h_v506 as ⟨v507, s311, hinv311, h_v507⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v495 h_v501 h_v506 v495 v501 v506
              store_step with ih.eo__24str_5fmembership_5fstr s311 v507 _ hinv311 h64 (hG.rem hrem) h_v507 as ⟨v508, s312, hinv312, h_v508⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_v507 v507
              ite_done hinv312 hG with (eo_ite_false_rep _ hx_486 h_v508)
            · ite_branch hbv_486
              ite_stuck hinv294 hG with hx_486)
          store_step with h_ite_v509 as ⟨v509, s295, hinv295, h_v509⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 h_v460 dropping h_ite_v509 h_v485 v485
          step as ⟨e_v510, he_v510⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s295 e_v510 (by rw [he_v510]; rfl) h_v460 h_v509 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v510, s296, hinv296, h_v510⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 h_v403 h_v459 dropping h_v460 h_v509 he_v510 e_v510 v460 v509
          store_step with ih.eo__24str_5fre_5fconsume_5frec s296 v403 v459 v510 _ _ _ hinv296 h64 (hG.rem hrem) h_v403 h_v459 h_v510 as ⟨v511, s297, hinv297, h_v511⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping h_v403 h_v459 h_v510 v403 v459 v510
          store_step with ih.eo__24str_5fmembership_5fre s297 v511 _ hinv297 h64 (hG.rem hrem) h_v511 as ⟨v512, s298, hinv298, h_v512⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 h_v352 dropping h_v511 v511
          store_step with ih.eo__24re_5funflatten s298 v352 v512 _ _ hinv298 h64 (hG.rem hrem) h_v352 h_v512 as ⟨v513, s299, hinv299, h_v513⟩ growing hG carrying h_a0 h_v2 h_v350 h_v351 dropping h_v352 h_v512 v352 v512
          step as ⟨e_v514, he_v514⟩
          store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s299 e_v514 (by rw [he_v514]; rfl) h_v351 h_v513 hinv299 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v514, s300, hinv300, h_v514⟩ growing hG carrying h_a0 h_v2 h_v350 dropping h_v351 h_v513 he_v514 e_v514 v351 v513
          store_step with Store.apply_mk_rep s300 v350 v514 _ _ hinv300 h64 h_v350 h_v514 as ⟨v515, s301, hinv301, h_v515⟩ growing hG carrying h_a0 h_v2 dropping h_v350 h_v514 v350 v514
          ite_done hinv301 hG with (eo_ite_false_rep _ hx_185 h_v515)
        · ite_branch hbv_185
          ite_stuck hinv111 hG with hx_185)
      store_step with h_ite_v516 as ⟨v516, s112, hinv112, h_v516⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v516 h_v184 v184
      ite_done hinv112 hG with (eo_ite_false_rep _ hx_23 h_v516)
    · ite_branch hbv_23
      ite_stuck hinv20 hG with hx_23)
  store_step with h_ite_v517 as ⟨v517, s21, hinv21, h_v517⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v517 h_v22 hinv20 s20 v22
  store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v518, s22, hinv22, h_v518⟩ growing hG carrying h_a0 h_v2 h_v517 dropping hinv21 s21
  step as ⟨e_v519, he_v519⟩
  store_step with Store.builtin_spec_eq s22 e_v519 (by rw [he_v519]; rfl) h_v517 h_v518 hinv22 h64 as ⟨v519, s23, hinv23, h_v519⟩ growing hG carrying h_a0 h_v2 dropping h_v517 h_v518 he_v519 hinv22 e_v519 s22 v517 v518
  have h_ite_v1560 := (show if_131_eo__24str_5fre_5fconsume s23 v519 a0 v2 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_131_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s23
    rcases Store.boolean_value_term h_v519 with ⟨hx_520, hbv_520⟩ | ⟨hx_520, hbv_520⟩ | ⟨hx_520, hbv_520⟩
    · ite_branch hbv_520
      store_step with Store.literal_boolean_spec s23 false hinv23 h64 as ⟨v520, s24, hinv24, h_v520⟩ growing hG carrying h_a0 h_v2 dropping h_v519 v519
      ite_done hinv24 hG with (eo_ite_true_rep _ hx_520 h_v520)
    · ite_branch hbv_520
      step as ⟨e_v521, he_v521⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s23 e_v521 (by rw [he_v521]; exact empty_args) hinv23 h64 as ⟨v521, s24, hinv24, h_v521⟩ growing hG carrying h_a0 h_v2 dropping h_v519 he_v521 e_v521 v519
      step as ⟨e_v522, he_v522⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s24 e_v522 (by rw [he_v522]; exact empty_args) hinv24 h64 as ⟨v522, s25, hinv25, h_v522⟩ growing hG carrying h_a0 h_v2 h_v521 dropping he_v522 e_v522
      step as ⟨e_v523, he_v523⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v523 (by rw [he_v523]; rfl) h_v522 h_a0 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v523, s26, hinv26, h_v523⟩ growing hG carrying h_a0 h_v2 h_v521 dropping h_v522 he_v523 hinv25 e_v523 s25 v522
      store_step with ih.eo__24str_5fflatten s26 v523 _ hinv26 h64 (hG.rem hrem) h_v523 as ⟨v524, s27, hinv27, h_v524⟩ growing hG carrying h_a0 h_v2 h_v521 dropping h_v523 hinv26 s26 v523
      step as ⟨e_v525, he_v525⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v525 (by rw [he_v525]; rfl) h_v521 h_v524 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v525, s28, hinv28, h_v525⟩ growing hG carrying h_a0 h_v2 dropping h_v521 h_v524 he_v525 hinv27 e_v525 s27 v521 v524
      store_step with Store.literal_boolean_spec s28 true hinv28 h64 as ⟨v526, s29, hinv29, h_v526⟩ growing hG carrying h_a0 h_v2 h_v525 dropping hinv28 s28
      store_step with ih.eo__24re_5fflatten s29 v526 v2 _ _ hinv29 h64 (hG.rem hrem) h_v526 h_v2 as ⟨v527, s30, hinv30, h_v527⟩ growing hG carrying h_a0 h_v2 h_v525 dropping h_v526 hinv29 s29 v526
      step as ⟨e_v528, he_v528⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s30 e_v528 (by rw [he_v528]; exact empty_args) hinv30 h64 as ⟨v528, s31, hinv31, h_v528⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 dropping he_v528 hinv30 e_v528 s30
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s31 _ _ rfl hinv31 h64 as ⟨v529, s32, hinv32, h_v529⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 h_v528 dropping hinv31 s31
      store_step with Store.apply_rep s32 v528 v529 _ _ hinv32 h64 h_v528 h_v529 (by ns_tac) (by ns_tac) as ⟨v530, s33, hinv33, h_v530⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 dropping h_v528 h_v529 hinv32 s32 v528 v529
      store_step with ih.eo__24re_5frev_5fmap_5frev s33 v527 v530 _ _ hinv33 h64 (hG.rem hrem) h_v527 h_v530 as ⟨v531, s34, hinv34, h_v531⟩ growing hG carrying h_a0 h_v2 h_v525 dropping h_v527 h_v530 hinv33 s33 v527 v530
      step as ⟨e_v532, he_v532⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s34 e_v532 (by rw [he_v532]; exact empty_args) hinv34 h64 as ⟨v532, s35, hinv35, h_v532⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 dropping he_v532 hinv34 e_v532 s34
      step as ⟨e_v533, he_v533⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s35 e_v533 (by rw [he_v533]; exact empty_args) hinv35 h64 as ⟨v533, s36, hinv36, h_v533⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping he_v533 hinv35 e_v533 s35
      step as ⟨e_v534, he_v534⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v534 (by rw [he_v534]; rfl) h_v533 h_a0 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v534, s37, hinv37, h_v534⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping h_v533 he_v534 hinv36 e_v534 s36 v533
      store_step with ih.eo__24str_5fflatten s37 v534 _ hinv37 h64 (hG.rem hrem) h_v534 as ⟨v535, s38, hinv38, h_v535⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping h_v534 hinv37 s37 v534
      step as ⟨e_v536, he_v536⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s38 e_v536 (by rw [he_v536]; rfl) h_v532 h_v535 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v536, s39, hinv39, h_v536⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 dropping h_v532 h_v535 he_v536 hinv38 e_v536 s38 v532 v535
      store_step with ih.eo__24str_5fre_5fconsume_5frec s39 v525 v531 v536 _ _ _ hinv39 h64 (hG.rem hrem) h_v525 h_v531 h_v536 as ⟨v537, s40, hinv40, h_v537⟩ growing hG carrying h_a0 h_v2 dropping h_v525 h_v531 h_v536 hinv39 s39 v525 v531 v536
      store_step with Store.literal_boolean_spec s40 false hinv40 h64 as ⟨v538, s41, hinv41, h_v538⟩ growing hG carrying h_a0 h_v2 h_v537 dropping hinv40 s40
      step as ⟨e_v539, he_v539⟩
      store_step with Store.builtin_spec_eq s41 e_v539 (by rw [he_v539]; rfl) h_v537 h_v538 hinv41 h64 as ⟨v539, s42, hinv42, h_v539⟩ growing hG carrying h_a0 h_v2 dropping h_v537 h_v538 he_v539 hinv41 e_v539 s41 v537 v538
      have h_ite_v1034 := (show if_83_eo__24str_5fre_5fconsume s42 v539 a0 v2 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_83_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s42
        rcases Store.boolean_value_term h_v539 with ⟨hx_540, hbv_540⟩ | ⟨hx_540, hbv_540⟩ | ⟨hx_540, hbv_540⟩
        · ite_branch hbv_540
          store_step with Store.literal_boolean_spec s42 false hinv42 h64 as ⟨v540, s43, hinv43, h_v540⟩ growing hG carrying h_a0 h_v2 dropping h_v539 v539
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_540 h_v540)
        · ite_branch hbv_540
          step as ⟨e_v541, he_v541⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s42 e_v541 (by rw [he_v541]; exact empty_args) hinv42 h64 as ⟨v541, s43, hinv43, h_v541⟩ growing hG carrying h_a0 h_v2 dropping h_v539 he_v541 e_v541 v539
          store_step with Store.literal_boolean_spec s43 true hinv43 h64 as ⟨v542, s44, hinv44, h_v542⟩ growing hG carrying h_a0 h_v2 h_v541 dropping
          step as ⟨e_v543, he_v543⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s44 e_v543 (by rw [he_v543]; exact empty_args) hinv44 h64 as ⟨v543, s45, hinv45, h_v543⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping he_v543 e_v543
          step as ⟨e_v544, he_v544⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v544 (by rw [he_v544]; exact empty_args) hinv45 h64 as ⟨v544, s46, hinv46, h_v544⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping he_v544 e_v544
          step as ⟨e_v545, he_v545⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s46 e_v545 (by rw [he_v545]; rfl) h_v544 h_a0 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v545, s47, hinv47, h_v545⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping h_v544 he_v545 e_v545 v544
          store_step with ih.eo__24str_5fflatten s47 v545 _ hinv47 h64 (hG.rem hrem) h_v545 as ⟨v546, s48, hinv48, h_v546⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v543 dropping h_v545 v545
          step as ⟨e_v547, he_v547⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s48 e_v547 (by rw [he_v547]; rfl) h_v543 h_v546 hinv48 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v547, s49, hinv49, h_v547⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v543 h_v546 he_v547 e_v547 v543 v546
          store_step with Store.literal_boolean_spec s49 true hinv49 h64 as ⟨v548, s50, hinv50, h_v548⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping
          store_step with ih.eo__24re_5fflatten s50 v548 v2 _ _ hinv50 h64 (hG.rem hrem) h_v548 h_v2 as ⟨v549, s51, hinv51, h_v549⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping h_v548 v548
          step as ⟨e_v550, he_v550⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s51 e_v550 (by rw [he_v550]; exact empty_args) hinv51 h64 as ⟨v550, s52, hinv52, h_v550⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 dropping he_v550 e_v550
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s52 _ _ rfl hinv52 h64 as ⟨v551, s53, hinv53, h_v551⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 h_v550 dropping
          store_step with Store.apply_rep s53 v550 v551 _ _ hinv53 h64 h_v550 h_v551 (by ns_tac) (by ns_tac) as ⟨v552, s54, hinv54, h_v552⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v549 dropping h_v550 h_v551 v550 v551
          store_step with ih.eo__24re_5frev_5fmap_5frev s54 v549 v552 _ _ hinv54 h64 (hG.rem hrem) h_v549 h_v552 as ⟨v553, s55, hinv55, h_v553⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 dropping h_v549 h_v552 v549 v552
          step as ⟨e_v554, he_v554⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s55 e_v554 (by rw [he_v554]; exact empty_args) hinv55 h64 as ⟨v554, s56, hinv56, h_v554⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 dropping he_v554 e_v554
          step as ⟨e_v555, he_v555⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s56 e_v555 (by rw [he_v555]; exact empty_args) hinv56 h64 as ⟨v555, s57, hinv57, h_v555⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping he_v555 e_v555
          step as ⟨e_v556, he_v556⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s57 e_v556 (by rw [he_v556]; rfl) h_v555 h_a0 hinv57 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v556, s58, hinv58, h_v556⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping h_v555 he_v556 e_v556 v555
          store_step with ih.eo__24str_5fflatten s58 v556 _ hinv58 h64 (hG.rem hrem) h_v556 as ⟨v557, s59, hinv59, h_v557⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 h_v554 dropping h_v556 v556
          step as ⟨e_v558, he_v558⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s59 e_v558 (by rw [he_v558]; rfl) h_v554 h_v557 hinv59 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v558, s60, hinv60, h_v558⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v547 h_v553 dropping h_v554 h_v557 he_v558 e_v558 v554 v557
          store_step with ih.eo__24str_5fre_5fconsume_5frec s60 v547 v553 v558 _ _ _ hinv60 h64 (hG.rem hrem) h_v547 h_v553 h_v558 as ⟨v559, s61, hinv61, h_v559⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v547 h_v553 h_v558 v547 v553 v558
          store_step with ih.eo__24str_5fmembership_5fre s61 v559 _ hinv61 h64 (hG.rem hrem) h_v559 as ⟨v560, s62, hinv62, h_v560⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v559 v559
          step as ⟨e_v561, he_v561⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s62 e_v561 (by rw [he_v561]; exact empty_args) hinv62 h64 as ⟨v561, s63, hinv63, h_v561⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 dropping he_v561 e_v561
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s63 _ _ rfl hinv63 h64 as ⟨v562, s64, hinv64, h_v562⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 h_v561 dropping
          store_step with Store.apply_rep s64 v561 v562 _ _ hinv64 h64 h_v561 h_v562 (by ns_tac) (by ns_tac) as ⟨v563, s65, hinv65, h_v563⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 h_v560 dropping h_v561 h_v562 v561 v562
          step as ⟨e_v564, he_v564⟩
          store_step with Store.builtin_spec_eq s65 e_v564 (by rw [he_v564]; rfl) h_v560 h_v563 hinv65 h64 as ⟨v564, s66, hinv66, h_v564⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v560 h_v563 he_v564 e_v564 v560 v563
          step as ⟨e_v565, he_v565⟩
          store_step with Store.builtin_spec_not s66 e_v565 (by rw [he_v565]; rfl) h_v564 hinv66 h64 as ⟨v565, s67, hinv67, h_v565⟩ growing hG carrying h_a0 h_v2 h_v541 h_v542 dropping h_v564 he_v565 e_v565 v564
          step as ⟨e_v566, he_v566⟩
          store_step with Store.builtin_spec_and s67 e_v566 (by rw [he_v566]; rfl) h_v542 h_v565 hinv67 h64 as ⟨v566, s68, hinv68, h_v566⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v542 h_v565 he_v566 e_v566 v542 v565
          have h_ite_v590 := (show if_43_eo__24str_5fre_5fconsume s68 v566 a0 v2 ⦃ r s' => s'.Inv ∧ s68.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_43_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s68
            rcases Store.boolean_value_term h_v566 with ⟨hx_567, hbv_567⟩ | ⟨hx_567, hbv_567⟩ | ⟨hx_567, hbv_567⟩
            · ite_branch hbv_567
              step as ⟨e_v567, he_v567⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s68 e_v567 (by rw [he_v567]; exact empty_args) hinv68 h64 as ⟨v567, s69, hinv69, h_v567⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v566 he_v567 e_v567 v566
              step as ⟨e_v568, he_v568⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v568 (by rw [he_v568]; exact empty_args) hinv69 h64 as ⟨v568, s70, hinv70, h_v568⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping he_v568 e_v568
              step as ⟨e_v569, he_v569⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v569 (by rw [he_v569]; rfl) h_v568 h_a0 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v569, s71, hinv71, h_v569⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping h_v568 he_v569 e_v569 v568
              store_step with ih.eo__24str_5fflatten s71 v569 _ hinv71 h64 (hG.rem hrem) h_v569 as ⟨v570, s72, hinv72, h_v570⟩ growing hG carrying h_a0 h_v2 h_v541 h_v567 dropping h_v569 v569
              step as ⟨e_v571, he_v571⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v571 (by rw [he_v571]; rfl) h_v567 h_v570 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v571, s73, hinv73, h_v571⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v567 h_v570 he_v571 e_v571 v567 v570
              ite_done hinv73 hG with (eo_ite_true_rep _ hx_567 h_v571)
            · ite_branch hbv_567
              step as ⟨e_v572, he_v572⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s68 e_v572 (by rw [he_v572]; exact empty_args) hinv68 h64 as ⟨v572, s69, hinv69, h_v572⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v566 he_v572 e_v572 v566
              step as ⟨e_v573, he_v573⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v573 (by rw [he_v573]; exact empty_args) hinv69 h64 as ⟨v573, s70, hinv70, h_v573⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping he_v573 e_v573
              step as ⟨e_v574, he_v574⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s70 e_v574 (by rw [he_v574]; rfl) h_v573 h_a0 hinv70 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v574, s71, hinv71, h_v574⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping h_v573 he_v574 e_v574 v573
              store_step with ih.eo__24str_5fflatten s71 v574 _ hinv71 h64 (hG.rem hrem) h_v574 as ⟨v575, s72, hinv72, h_v575⟩ growing hG carrying h_a0 h_v2 h_v541 h_v572 dropping h_v574 v574
              step as ⟨e_v576, he_v576⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s72 e_v576 (by rw [he_v576]; rfl) h_v572 h_v575 hinv72 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v576, s73, hinv73, h_v576⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v572 h_v575 he_v576 e_v576 v572 v575
              store_step with Store.literal_boolean_spec s73 true hinv73 h64 as ⟨v577, s74, hinv74, h_v577⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping
              store_step with ih.eo__24re_5fflatten s74 v577 v2 _ _ hinv74 h64 (hG.rem hrem) h_v577 h_v2 as ⟨v578, s75, hinv75, h_v578⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping h_v577 v577
              step as ⟨e_v579, he_v579⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s75 e_v579 (by rw [he_v579]; exact empty_args) hinv75 h64 as ⟨v579, s76, hinv76, h_v579⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 dropping he_v579 e_v579
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v580, s77, hinv77, h_v580⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 h_v579 dropping
              store_step with Store.apply_rep s77 v579 v580 _ _ hinv77 h64 h_v579 h_v580 (by ns_tac) (by ns_tac) as ⟨v581, s78, hinv78, h_v581⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v578 dropping h_v579 h_v580 v579 v580
              store_step with ih.eo__24re_5frev_5fmap_5frev s78 v578 v581 _ _ hinv78 h64 (hG.rem hrem) h_v578 h_v581 as ⟨v582, s79, hinv79, h_v582⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 dropping h_v578 h_v581 v578 v581
              step as ⟨e_v583, he_v583⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v583 (by rw [he_v583]; exact empty_args) hinv79 h64 as ⟨v583, s80, hinv80, h_v583⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 dropping he_v583 e_v583
              step as ⟨e_v584, he_v584⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v584 (by rw [he_v584]; exact empty_args) hinv80 h64 as ⟨v584, s81, hinv81, h_v584⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping he_v584 e_v584
              step as ⟨e_v585, he_v585⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s81 e_v585 (by rw [he_v585]; rfl) h_v584 h_a0 hinv81 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v585, s82, hinv82, h_v585⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping h_v584 he_v585 e_v585 v584
              store_step with ih.eo__24str_5fflatten s82 v585 _ hinv82 h64 (hG.rem hrem) h_v585 as ⟨v586, s83, hinv83, h_v586⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 h_v583 dropping h_v585 v585
              step as ⟨e_v587, he_v587⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s83 e_v587 (by rw [he_v587]; rfl) h_v583 h_v586 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v587, s84, hinv84, h_v587⟩ growing hG carrying h_a0 h_v2 h_v541 h_v576 h_v582 dropping h_v583 h_v586 he_v587 e_v587 v583 v586
              store_step with ih.eo__24str_5fre_5fconsume_5frec s84 v576 v582 v587 _ _ _ hinv84 h64 (hG.rem hrem) h_v576 h_v582 h_v587 as ⟨v588, s85, hinv85, h_v588⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v576 h_v582 h_v587 v576 v582 v587
              store_step with ih.eo__24str_5fmembership_5fstr s85 v588 _ hinv85 h64 (hG.rem hrem) h_v588 as ⟨v589, s86, hinv86, h_v589⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_v588 v588
              ite_done hinv86 hG with (eo_ite_false_rep _ hx_567 h_v589)
            · ite_branch hbv_567
              ite_stuck hinv68 hG with hx_567)
          store_step with h_ite_v590 as ⟨v590, s69, hinv69, h_v590⟩ growing hG carrying h_a0 h_v2 h_v541 dropping h_ite_v590 h_v566 v566
          step as ⟨e_v591, he_v591⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s69 e_v591 (by rw [he_v591]; rfl) h_v541 h_v590 hinv69 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v591, s70, hinv70, h_v591⟩ growing hG carrying h_a0 h_v2 dropping h_v541 h_v590 he_v591 e_v591 v541 v590
          store_step with Store.literal_boolean_spec s70 true hinv70 h64 as ⟨v592, s71, hinv71, h_v592⟩ growing hG carrying h_a0 h_v2 h_v591 dropping
          store_step with Store.literal_boolean_spec s71 true hinv71 h64 as ⟨v593, s72, hinv72, h_v593⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping
          step as ⟨e_v594, he_v594⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s72 e_v594 (by rw [he_v594]; exact empty_args) hinv72 h64 as ⟨v594, s73, hinv73, h_v594⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping he_v594 e_v594
          step as ⟨e_v595, he_v595⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v595 (by rw [he_v595]; exact empty_args) hinv73 h64 as ⟨v595, s74, hinv74, h_v595⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping he_v595 e_v595
          step as ⟨e_v596, he_v596⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s74 e_v596 (by rw [he_v596]; rfl) h_v595 h_a0 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v596, s75, hinv75, h_v596⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping h_v595 he_v596 e_v596 v595
          store_step with ih.eo__24str_5fflatten s75 v596 _ hinv75 h64 (hG.rem hrem) h_v596 as ⟨v597, s76, hinv76, h_v597⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v594 dropping h_v596 v596
          step as ⟨e_v598, he_v598⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s76 e_v598 (by rw [he_v598]; rfl) h_v594 h_v597 hinv76 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v598, s77, hinv77, h_v598⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v594 h_v597 he_v598 e_v598 v594 v597
          store_step with Store.literal_boolean_spec s77 true hinv77 h64 as ⟨v599, s78, hinv78, h_v599⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping
          store_step with ih.eo__24re_5fflatten s78 v599 v2 _ _ hinv78 h64 (hG.rem hrem) h_v599 h_v2 as ⟨v600, s79, hinv79, h_v600⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping h_v599 v599
          step as ⟨e_v601, he_v601⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s79 e_v601 (by rw [he_v601]; exact empty_args) hinv79 h64 as ⟨v601, s80, hinv80, h_v601⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 dropping he_v601 e_v601
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s80 _ _ rfl hinv80 h64 as ⟨v602, s81, hinv81, h_v602⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 h_v601 dropping
          store_step with Store.apply_rep s81 v601 v602 _ _ hinv81 h64 h_v601 h_v602 (by ns_tac) (by ns_tac) as ⟨v603, s82, hinv82, h_v603⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v600 dropping h_v601 h_v602 v601 v602
          store_step with ih.eo__24re_5frev_5fmap_5frev s82 v600 v603 _ _ hinv82 h64 (hG.rem hrem) h_v600 h_v603 as ⟨v604, s83, hinv83, h_v604⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 dropping h_v600 h_v603 v600 v603
          step as ⟨e_v605, he_v605⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s83 e_v605 (by rw [he_v605]; exact empty_args) hinv83 h64 as ⟨v605, s84, hinv84, h_v605⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 dropping he_v605 e_v605
          step as ⟨e_v606, he_v606⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v606 (by rw [he_v606]; exact empty_args) hinv84 h64 as ⟨v606, s85, hinv85, h_v606⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping he_v606 e_v606
          step as ⟨e_v607, he_v607⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s85 e_v607 (by rw [he_v607]; rfl) h_v606 h_a0 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v607, s86, hinv86, h_v607⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping h_v606 he_v607 e_v607 v606
          store_step with ih.eo__24str_5fflatten s86 v607 _ hinv86 h64 (hG.rem hrem) h_v607 as ⟨v608, s87, hinv87, h_v608⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 h_v605 dropping h_v607 v607
          step as ⟨e_v609, he_v609⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s87 e_v609 (by rw [he_v609]; rfl) h_v605 h_v608 hinv87 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v609, s88, hinv88, h_v609⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v598 h_v604 dropping h_v605 h_v608 he_v609 e_v609 v605 v608
          store_step with ih.eo__24str_5fre_5fconsume_5frec s88 v598 v604 v609 _ _ _ hinv88 h64 (hG.rem hrem) h_v598 h_v604 h_v609 as ⟨v610, s89, hinv89, h_v610⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v598 h_v604 h_v609 v598 v604 v609
          store_step with ih.eo__24str_5fmembership_5fre s89 v610 _ hinv89 h64 (hG.rem hrem) h_v610 as ⟨v611, s90, hinv90, h_v611⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v610 v610
          step as ⟨e_v612, he_v612⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s90 e_v612 (by rw [he_v612]; exact empty_args) hinv90 h64 as ⟨v612, s91, hinv91, h_v612⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 dropping he_v612 e_v612
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s91 _ _ rfl hinv91 h64 as ⟨v613, s92, hinv92, h_v613⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 h_v612 dropping
          store_step with Store.apply_rep s92 v612 v613 _ _ hinv92 h64 h_v612 h_v613 (by ns_tac) (by ns_tac) as ⟨v614, s93, hinv93, h_v614⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 h_v611 dropping h_v612 h_v613 v612 v613
          step as ⟨e_v615, he_v615⟩
          store_step with Store.builtin_spec_eq s93 e_v615 (by rw [he_v615]; rfl) h_v611 h_v614 hinv93 h64 as ⟨v615, s94, hinv94, h_v615⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v611 h_v614 he_v615 e_v615 v611 v614
          step as ⟨e_v616, he_v616⟩
          store_step with Store.builtin_spec_not s94 e_v616 (by rw [he_v616]; rfl) h_v615 hinv94 h64 as ⟨v616, s95, hinv95, h_v616⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v593 dropping h_v615 he_v616 e_v616 v615
          step as ⟨e_v617, he_v617⟩
          store_step with Store.builtin_spec_and s95 e_v617 (by rw [he_v617]; rfl) h_v593 h_v616 hinv95 h64 as ⟨v617, s96, hinv96, h_v617⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v593 h_v616 he_v617 e_v617 v593 v616
          have h_ite_v642 := (show if_45_eo__24str_5fre_5fconsume s96 v617 v2 a0 ⦃ r s' => s'.Inv ∧ s96.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_45_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s96
            rcases Store.boolean_value_term h_v617 with ⟨hx_618, hbv_618⟩ | ⟨hx_618, hbv_618⟩ | ⟨hx_618, hbv_618⟩
            · ite_branch hbv_618
              store_step with Store.literal_boolean_spec s96 true hinv96 h64 as ⟨v618, s97, hinv97, h_v618⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v617 v617
              store_step with ih.eo__24re_5fflatten s97 v618 v2 _ _ hinv97 h64 (hG.rem hrem) h_v618 h_v2 as ⟨v619, s98, hinv98, h_v619⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v618 v618
              step as ⟨e_v620, he_v620⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s98 e_v620 (by rw [he_v620]; exact empty_args) hinv98 h64 as ⟨v620, s99, hinv99, h_v620⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v619 dropping he_v620 e_v620
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s99 _ _ rfl hinv99 h64 as ⟨v621, s100, hinv100, h_v621⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v619 h_v620 dropping
              store_step with Store.apply_rep s100 v620 v621 _ _ hinv100 h64 h_v620 h_v621 (by ns_tac) (by ns_tac) as ⟨v622, s101, hinv101, h_v622⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v619 dropping h_v620 h_v621 v620 v621
              store_step with ih.eo__24re_5frev_5fmap_5frev s101 v619 v622 _ _ hinv101 h64 (hG.rem hrem) h_v619 h_v622 as ⟨v623, s102, hinv102, h_v623⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v619 h_v622 v619 v622
              ite_done hinv102 hG with (eo_ite_true_rep _ hx_618 h_v623)
            · ite_branch hbv_618
              step as ⟨e_v624, he_v624⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s96 e_v624 (by rw [he_v624]; exact empty_args) hinv96 h64 as ⟨v624, s97, hinv97, h_v624⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v617 he_v624 e_v624 v617
              step as ⟨e_v625, he_v625⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s97 e_v625 (by rw [he_v625]; exact empty_args) hinv97 h64 as ⟨v625, s98, hinv98, h_v625⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v624 dropping he_v625 e_v625
              step as ⟨e_v626, he_v626⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s98 e_v626 (by rw [he_v626]; rfl) h_v625 h_a0 hinv98 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v626, s99, hinv99, h_v626⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v624 dropping h_v625 he_v626 e_v626 v625
              store_step with ih.eo__24str_5fflatten s99 v626 _ hinv99 h64 (hG.rem hrem) h_v626 as ⟨v627, s100, hinv100, h_v627⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v624 dropping h_v626 v626
              step as ⟨e_v628, he_v628⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s100 e_v628 (by rw [he_v628]; rfl) h_v624 h_v627 hinv100 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v628, s101, hinv101, h_v628⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v624 h_v627 he_v628 e_v628 v624 v627
              store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v629, s102, hinv102, h_v629⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 dropping
              store_step with ih.eo__24re_5fflatten s102 v629 v2 _ _ hinv102 h64 (hG.rem hrem) h_v629 h_v2 as ⟨v630, s103, hinv103, h_v630⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 dropping h_v629 v629
              step as ⟨e_v631, he_v631⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s103 e_v631 (by rw [he_v631]; exact empty_args) hinv103 h64 as ⟨v631, s104, hinv104, h_v631⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v630 dropping he_v631 e_v631
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s104 _ _ rfl hinv104 h64 as ⟨v632, s105, hinv105, h_v632⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v630 h_v631 dropping
              store_step with Store.apply_rep s105 v631 v632 _ _ hinv105 h64 h_v631 h_v632 (by ns_tac) (by ns_tac) as ⟨v633, s106, hinv106, h_v633⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v630 dropping h_v631 h_v632 v631 v632
              store_step with ih.eo__24re_5frev_5fmap_5frev s106 v630 v633 _ _ hinv106 h64 (hG.rem hrem) h_v630 h_v633 as ⟨v634, s107, hinv107, h_v634⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 dropping h_v630 h_v633 v630 v633
              step as ⟨e_v635, he_v635⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s107 e_v635 (by rw [he_v635]; exact empty_args) hinv107 h64 as ⟨v635, s108, hinv108, h_v635⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v634 dropping he_v635 e_v635
              step as ⟨e_v636, he_v636⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s108 e_v636 (by rw [he_v636]; exact empty_args) hinv108 h64 as ⟨v636, s109, hinv109, h_v636⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v634 h_v635 dropping he_v636 e_v636
              step as ⟨e_v637, he_v637⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s109 e_v637 (by rw [he_v637]; rfl) h_v636 h_a0 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v637, s110, hinv110, h_v637⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v634 h_v635 dropping h_v636 he_v637 e_v637 v636
              store_step with ih.eo__24str_5fflatten s110 v637 _ hinv110 h64 (hG.rem hrem) h_v637 as ⟨v638, s111, hinv111, h_v638⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v634 h_v635 dropping h_v637 v637
              step as ⟨e_v639, he_v639⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s111 e_v639 (by rw [he_v639]; rfl) h_v635 h_v638 hinv111 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v639, s112, hinv112, h_v639⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 h_v628 h_v634 dropping h_v635 h_v638 he_v639 e_v639 v635 v638
              store_step with ih.eo__24str_5fre_5fconsume_5frec s112 v628 v634 v639 _ _ _ hinv112 h64 (hG.rem hrem) h_v628 h_v634 h_v639 as ⟨v640, s113, hinv113, h_v640⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v628 h_v634 h_v639 v628 v634 v639
              store_step with ih.eo__24str_5fmembership_5fre s113 v640 _ hinv113 h64 (hG.rem hrem) h_v640 as ⟨v641, s114, hinv114, h_v641⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_v640 v640
              ite_done hinv114 hG with (eo_ite_false_rep _ hx_618 h_v641)
            · ite_branch hbv_618
              ite_stuck hinv96 hG with hx_618)
          store_step with h_ite_v642 as ⟨v642, s97, hinv97, h_v642⟩ growing hG carrying h_a0 h_v2 h_v591 h_v592 dropping h_ite_v642 h_v617 v617
          store_step with ih.eo__24re_5fflatten s97 v592 v642 _ _ hinv97 h64 (hG.rem hrem) h_v592 h_v642 as ⟨v643, s98, hinv98, h_v643⟩ growing hG carrying h_a0 h_v2 h_v591 dropping h_v592 h_v642 v592 v642
          step as ⟨e_v644, he_v644⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s98 e_v644 (by rw [he_v644]; exact empty_args) hinv98 h64 as ⟨v644, s99, hinv99, h_v644⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 dropping he_v644 e_v644
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s99 _ _ rfl hinv99 h64 as ⟨v645, s100, hinv100, h_v645⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 h_v644 dropping
          store_step with Store.apply_rep s100 v644 v645 _ _ hinv100 h64 h_v644 h_v645 (by ns_tac) (by ns_tac) as ⟨v646, s101, hinv101, h_v646⟩ growing hG carrying h_a0 h_v2 h_v591 h_v643 dropping h_v644 h_v645 v644 v645
          store_step with ih.eo__24re_5frev_5fmap_5frev s101 v643 v646 _ _ hinv101 h64 (hG.rem hrem) h_v643 h_v646 as ⟨v647, s102, hinv102, h_v647⟩ growing hG carrying h_a0 h_v2 h_v591 dropping h_v643 h_v646 v643 v646
          step as ⟨e_v648, he_v648⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s102 e_v648 (by rw [he_v648]; exact empty_args) hinv102 h64 as ⟨v648, s103, hinv103, h_v648⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 dropping he_v648 e_v648
          store_step with Store.literal_boolean_spec s103 true hinv103 h64 as ⟨v649, s104, hinv104, h_v649⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping
          step as ⟨e_v650, he_v650⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s104 e_v650 (by rw [he_v650]; exact empty_args) hinv104 h64 as ⟨v650, s105, hinv105, h_v650⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping he_v650 e_v650
          step as ⟨e_v651, he_v651⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s105 e_v651 (by rw [he_v651]; exact empty_args) hinv105 h64 as ⟨v651, s106, hinv106, h_v651⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping he_v651 e_v651
          step as ⟨e_v652, he_v652⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s106 e_v652 (by rw [he_v652]; rfl) h_v651 h_a0 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v652, s107, hinv107, h_v652⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping h_v651 he_v652 e_v652 v651
          store_step with ih.eo__24str_5fflatten s107 v652 _ hinv107 h64 (hG.rem hrem) h_v652 as ⟨v653, s108, hinv108, h_v653⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v650 dropping h_v652 v652
          step as ⟨e_v654, he_v654⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s108 e_v654 (by rw [he_v654]; rfl) h_v650 h_v653 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v654, s109, hinv109, h_v654⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v650 h_v653 he_v654 e_v654 v650 v653
          store_step with Store.literal_boolean_spec s109 true hinv109 h64 as ⟨v655, s110, hinv110, h_v655⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping
          store_step with ih.eo__24re_5fflatten s110 v655 v2 _ _ hinv110 h64 (hG.rem hrem) h_v655 h_v2 as ⟨v656, s111, hinv111, h_v656⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping h_v655 v655
          step as ⟨e_v657, he_v657⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s111 e_v657 (by rw [he_v657]; exact empty_args) hinv111 h64 as ⟨v657, s112, hinv112, h_v657⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 dropping he_v657 e_v657
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s112 _ _ rfl hinv112 h64 as ⟨v658, s113, hinv113, h_v658⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 h_v657 dropping
          store_step with Store.apply_rep s113 v657 v658 _ _ hinv113 h64 h_v657 h_v658 (by ns_tac) (by ns_tac) as ⟨v659, s114, hinv114, h_v659⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v656 dropping h_v657 h_v658 v657 v658
          store_step with ih.eo__24re_5frev_5fmap_5frev s114 v656 v659 _ _ hinv114 h64 (hG.rem hrem) h_v656 h_v659 as ⟨v660, s115, hinv115, h_v660⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 dropping h_v656 h_v659 v656 v659
          step as ⟨e_v661, he_v661⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s115 e_v661 (by rw [he_v661]; exact empty_args) hinv115 h64 as ⟨v661, s116, hinv116, h_v661⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 dropping he_v661 e_v661
          step as ⟨e_v662, he_v662⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v662 (by rw [he_v662]; exact empty_args) hinv116 h64 as ⟨v662, s117, hinv117, h_v662⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping he_v662 e_v662
          step as ⟨e_v663, he_v663⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s117 e_v663 (by rw [he_v663]; rfl) h_v662 h_a0 hinv117 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v663, s118, hinv118, h_v663⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping h_v662 he_v663 e_v663 v662
          store_step with ih.eo__24str_5fflatten s118 v663 _ hinv118 h64 (hG.rem hrem) h_v663 as ⟨v664, s119, hinv119, h_v664⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 h_v661 dropping h_v663 v663
          step as ⟨e_v665, he_v665⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s119 e_v665 (by rw [he_v665]; rfl) h_v661 h_v664 hinv119 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v665, s120, hinv120, h_v665⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v654 h_v660 dropping h_v661 h_v664 he_v665 e_v665 v661 v664
          store_step with ih.eo__24str_5fre_5fconsume_5frec s120 v654 v660 v665 _ _ _ hinv120 h64 (hG.rem hrem) h_v654 h_v660 h_v665 as ⟨v666, s121, hinv121, h_v666⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v654 h_v660 h_v665 v654 v660 v665
          store_step with ih.eo__24str_5fmembership_5fre s121 v666 _ hinv121 h64 (hG.rem hrem) h_v666 as ⟨v667, s122, hinv122, h_v667⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v666 v666
          step as ⟨e_v668, he_v668⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s122 e_v668 (by rw [he_v668]; exact empty_args) hinv122 h64 as ⟨v668, s123, hinv123, h_v668⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 dropping he_v668 e_v668
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s123 _ _ rfl hinv123 h64 as ⟨v669, s124, hinv124, h_v669⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 h_v668 dropping
          store_step with Store.apply_rep s124 v668 v669 _ _ hinv124 h64 h_v668 h_v669 (by ns_tac) (by ns_tac) as ⟨v670, s125, hinv125, h_v670⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 h_v667 dropping h_v668 h_v669 v668 v669
          step as ⟨e_v671, he_v671⟩
          store_step with Store.builtin_spec_eq s125 e_v671 (by rw [he_v671]; rfl) h_v667 h_v670 hinv125 h64 as ⟨v671, s126, hinv126, h_v671⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v667 h_v670 he_v671 e_v671 v667 v670
          step as ⟨e_v672, he_v672⟩
          store_step with Store.builtin_spec_not s126 e_v672 (by rw [he_v672]; rfl) h_v671 hinv126 h64 as ⟨v672, s127, hinv127, h_v672⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v649 dropping h_v671 he_v672 e_v672 v671
          step as ⟨e_v673, he_v673⟩
          store_step with Store.builtin_spec_and s127 e_v673 (by rw [he_v673]; rfl) h_v649 h_v672 hinv127 h64 as ⟨v673, s128, hinv128, h_v673⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v649 h_v672 he_v673 e_v673 v649 v672
          have h_ite_v697 := (show if_47_eo__24str_5fre_5fconsume s128 v673 a0 v2 ⦃ r s' => s'.Inv ∧ s128.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_47_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s128
            rcases Store.boolean_value_term h_v673 with ⟨hx_674, hbv_674⟩ | ⟨hx_674, hbv_674⟩ | ⟨hx_674, hbv_674⟩
            · ite_branch hbv_674
              step as ⟨e_v674, he_v674⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s128 e_v674 (by rw [he_v674]; exact empty_args) hinv128 h64 as ⟨v674, s129, hinv129, h_v674⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v673 he_v674 e_v674 v673
              step as ⟨e_v675, he_v675⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s129 e_v675 (by rw [he_v675]; exact empty_args) hinv129 h64 as ⟨v675, s130, hinv130, h_v675⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping he_v675 e_v675
              step as ⟨e_v676, he_v676⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s130 e_v676 (by rw [he_v676]; rfl) h_v675 h_a0 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v676, s131, hinv131, h_v676⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping h_v675 he_v676 e_v676 v675
              store_step with ih.eo__24str_5fflatten s131 v676 _ hinv131 h64 (hG.rem hrem) h_v676 as ⟨v677, s132, hinv132, h_v677⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v674 dropping h_v676 v676
              step as ⟨e_v678, he_v678⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s132 e_v678 (by rw [he_v678]; rfl) h_v674 h_v677 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v678, s133, hinv133, h_v678⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v674 h_v677 he_v678 e_v678 v674 v677
              ite_done hinv133 hG with (eo_ite_true_rep _ hx_674 h_v678)
            · ite_branch hbv_674
              step as ⟨e_v679, he_v679⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s128 e_v679 (by rw [he_v679]; exact empty_args) hinv128 h64 as ⟨v679, s129, hinv129, h_v679⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v673 he_v679 e_v679 v673
              step as ⟨e_v680, he_v680⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s129 e_v680 (by rw [he_v680]; exact empty_args) hinv129 h64 as ⟨v680, s130, hinv130, h_v680⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping he_v680 e_v680
              step as ⟨e_v681, he_v681⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s130 e_v681 (by rw [he_v681]; rfl) h_v680 h_a0 hinv130 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v681, s131, hinv131, h_v681⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping h_v680 he_v681 e_v681 v680
              store_step with ih.eo__24str_5fflatten s131 v681 _ hinv131 h64 (hG.rem hrem) h_v681 as ⟨v682, s132, hinv132, h_v682⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v679 dropping h_v681 v681
              step as ⟨e_v683, he_v683⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s132 e_v683 (by rw [he_v683]; rfl) h_v679 h_v682 hinv132 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v683, s133, hinv133, h_v683⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v679 h_v682 he_v683 e_v683 v679 v682
              store_step with Store.literal_boolean_spec s133 true hinv133 h64 as ⟨v684, s134, hinv134, h_v684⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping
              store_step with ih.eo__24re_5fflatten s134 v684 v2 _ _ hinv134 h64 (hG.rem hrem) h_v684 h_v2 as ⟨v685, s135, hinv135, h_v685⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping h_v684 v684
              step as ⟨e_v686, he_v686⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s135 e_v686 (by rw [he_v686]; exact empty_args) hinv135 h64 as ⟨v686, s136, hinv136, h_v686⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 dropping he_v686 e_v686
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s136 _ _ rfl hinv136 h64 as ⟨v687, s137, hinv137, h_v687⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 h_v686 dropping
              store_step with Store.apply_rep s137 v686 v687 _ _ hinv137 h64 h_v686 h_v687 (by ns_tac) (by ns_tac) as ⟨v688, s138, hinv138, h_v688⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v685 dropping h_v686 h_v687 v686 v687
              store_step with ih.eo__24re_5frev_5fmap_5frev s138 v685 v688 _ _ hinv138 h64 (hG.rem hrem) h_v685 h_v688 as ⟨v689, s139, hinv139, h_v689⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 dropping h_v685 h_v688 v685 v688
              step as ⟨e_v690, he_v690⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s139 e_v690 (by rw [he_v690]; exact empty_args) hinv139 h64 as ⟨v690, s140, hinv140, h_v690⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 dropping he_v690 e_v690
              step as ⟨e_v691, he_v691⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s140 e_v691 (by rw [he_v691]; exact empty_args) hinv140 h64 as ⟨v691, s141, hinv141, h_v691⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping he_v691 e_v691
              step as ⟨e_v692, he_v692⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s141 e_v692 (by rw [he_v692]; rfl) h_v691 h_a0 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v692, s142, hinv142, h_v692⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping h_v691 he_v692 e_v692 v691
              store_step with ih.eo__24str_5fflatten s142 v692 _ hinv142 h64 (hG.rem hrem) h_v692 as ⟨v693, s143, hinv143, h_v693⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 h_v690 dropping h_v692 v692
              step as ⟨e_v694, he_v694⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s143 e_v694 (by rw [he_v694]; rfl) h_v690 h_v693 hinv143 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v694, s144, hinv144, h_v694⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 h_v683 h_v689 dropping h_v690 h_v693 he_v694 e_v694 v690 v693
              store_step with ih.eo__24str_5fre_5fconsume_5frec s144 v683 v689 v694 _ _ _ hinv144 h64 (hG.rem hrem) h_v683 h_v689 h_v694 as ⟨v695, s145, hinv145, h_v695⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v683 h_v689 h_v694 v683 v689 v694
              store_step with ih.eo__24str_5fmembership_5fstr s145 v695 _ hinv145 h64 (hG.rem hrem) h_v695 as ⟨v696, s146, hinv146, h_v696⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_v695 v695
              ite_done hinv146 hG with (eo_ite_false_rep _ hx_674 h_v696)
            · ite_branch hbv_674
              ite_stuck hinv128 hG with hx_674)
          store_step with h_ite_v697 as ⟨v697, s129, hinv129, h_v697⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 h_v648 dropping h_ite_v697 h_v673 v673
          step as ⟨e_v698, he_v698⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s129 e_v698 (by rw [he_v698]; rfl) h_v648 h_v697 hinv129 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v698, s130, hinv130, h_v698⟩ growing hG carrying h_a0 h_v2 h_v591 h_v647 dropping h_v648 h_v697 he_v698 e_v698 v648 v697
          store_step with ih.eo__24str_5fre_5fconsume_5frec s130 v591 v647 v698 _ _ _ hinv130 h64 (hG.rem hrem) h_v591 h_v647 h_v698 as ⟨v699, s131, hinv131, h_v699⟩ growing hG carrying h_a0 h_v2 dropping h_v591 h_v647 h_v698 v591 v647 v698
          store_step with Store.literal_boolean_spec s131 false hinv131 h64 as ⟨v700, s132, hinv132, h_v700⟩ growing hG carrying h_a0 h_v2 h_v699 dropping
          step as ⟨e_v701, he_v701⟩
          store_step with Store.builtin_spec_eq s132 e_v701 (by rw [he_v701]; rfl) h_v699 h_v700 hinv132 h64 as ⟨v701, s133, hinv133, h_v701⟩ growing hG carrying h_a0 h_v2 dropping h_v699 h_v700 he_v701 e_v701 v699 v700
          have h_ite_v1033 := (show if_75_eo__24str_5fre_5fconsume s133 v701 a0 v2 ⦃ r s' => s'.Inv ∧ s133.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_75_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s133
            rcases Store.boolean_value_term h_v701 with ⟨hx_702, hbv_702⟩ | ⟨hx_702, hbv_702⟩ | ⟨hx_702, hbv_702⟩
            · ite_branch hbv_702
              store_step with Store.literal_boolean_spec s133 false hinv133 h64 as ⟨v702, s134, hinv134, h_v702⟩ growing hG carrying h_a0 h_v2 dropping h_v701 v701
              ite_done hinv134 hG with (eo_ite_true_rep _ hx_702 h_v702)
            · ite_branch hbv_702
              step as ⟨e_v703, he_v703⟩
              store_step with CtorSpec.eo_str_2ein_5fre.construct s133 e_v703 (by rw [he_v703]; exact empty_args) hinv133 h64 as ⟨v703, s134, hinv134, h_v703⟩ growing hG carrying h_a0 h_v2 dropping h_v701 he_v703 e_v703 v701
              step as ⟨e_v704, he_v704⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s134 e_v704 (by rw [he_v704]; exact empty_args) hinv134 h64 as ⟨v704, s135, hinv135, h_v704⟩ growing hG carrying h_a0 h_v2 h_v703 dropping he_v704 e_v704
              step as ⟨e_v705, he_v705⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s135 e_v705 (by rw [he_v705]; exact empty_args) hinv135 h64 as ⟨v705, s136, hinv136, h_v705⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping he_v705 e_v705
              store_step with Store.literal_boolean_spec s136 true hinv136 h64 as ⟨v706, s137, hinv137, h_v706⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping
              step as ⟨e_v707, he_v707⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s137 e_v707 (by rw [he_v707]; exact empty_args) hinv137 h64 as ⟨v707, s138, hinv138, h_v707⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping he_v707 e_v707
              step as ⟨e_v708, he_v708⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s138 e_v708 (by rw [he_v708]; exact empty_args) hinv138 h64 as ⟨v708, s139, hinv139, h_v708⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping he_v708 e_v708
              step as ⟨e_v709, he_v709⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s139 e_v709 (by rw [he_v709]; rfl) h_v708 h_a0 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v709, s140, hinv140, h_v709⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping h_v708 he_v709 e_v709 v708
              store_step with ih.eo__24str_5fflatten s140 v709 _ hinv140 h64 (hG.rem hrem) h_v709 as ⟨v710, s141, hinv141, h_v710⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v707 dropping h_v709 v709
              step as ⟨e_v711, he_v711⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s141 e_v711 (by rw [he_v711]; rfl) h_v707 h_v710 hinv141 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v711, s142, hinv142, h_v711⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v707 h_v710 he_v711 e_v711 v707 v710
              store_step with Store.literal_boolean_spec s142 true hinv142 h64 as ⟨v712, s143, hinv143, h_v712⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping
              store_step with ih.eo__24re_5fflatten s143 v712 v2 _ _ hinv143 h64 (hG.rem hrem) h_v712 h_v2 as ⟨v713, s144, hinv144, h_v713⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping h_v712 v712
              step as ⟨e_v714, he_v714⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s144 e_v714 (by rw [he_v714]; exact empty_args) hinv144 h64 as ⟨v714, s145, hinv145, h_v714⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 dropping he_v714 e_v714
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s145 _ _ rfl hinv145 h64 as ⟨v715, s146, hinv146, h_v715⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 h_v714 dropping
              store_step with Store.apply_rep s146 v714 v715 _ _ hinv146 h64 h_v714 h_v715 (by ns_tac) (by ns_tac) as ⟨v716, s147, hinv147, h_v716⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v713 dropping h_v714 h_v715 v714 v715
              store_step with ih.eo__24re_5frev_5fmap_5frev s147 v713 v716 _ _ hinv147 h64 (hG.rem hrem) h_v713 h_v716 as ⟨v717, s148, hinv148, h_v717⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 dropping h_v713 h_v716 v713 v716
              step as ⟨e_v718, he_v718⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s148 e_v718 (by rw [he_v718]; exact empty_args) hinv148 h64 as ⟨v718, s149, hinv149, h_v718⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 dropping he_v718 e_v718
              step as ⟨e_v719, he_v719⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s149 e_v719 (by rw [he_v719]; exact empty_args) hinv149 h64 as ⟨v719, s150, hinv150, h_v719⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping he_v719 e_v719
              step as ⟨e_v720, he_v720⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s150 e_v720 (by rw [he_v720]; rfl) h_v719 h_a0 hinv150 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v720, s151, hinv151, h_v720⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping h_v719 he_v720 e_v720 v719
              store_step with ih.eo__24str_5fflatten s151 v720 _ hinv151 h64 (hG.rem hrem) h_v720 as ⟨v721, s152, hinv152, h_v721⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 h_v718 dropping h_v720 v720
              step as ⟨e_v722, he_v722⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s152 e_v722 (by rw [he_v722]; rfl) h_v718 h_v721 hinv152 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v722, s153, hinv153, h_v722⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v711 h_v717 dropping h_v718 h_v721 he_v722 e_v722 v718 v721
              store_step with ih.eo__24str_5fre_5fconsume_5frec s153 v711 v717 v722 _ _ _ hinv153 h64 (hG.rem hrem) h_v711 h_v717 h_v722 as ⟨v723, s154, hinv154, h_v723⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v711 h_v717 h_v722 v711 v717 v722
              store_step with ih.eo__24str_5fmembership_5fre s154 v723 _ hinv154 h64 (hG.rem hrem) h_v723 as ⟨v724, s155, hinv155, h_v724⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v723 v723
              step as ⟨e_v725, he_v725⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s155 e_v725 (by rw [he_v725]; exact empty_args) hinv155 h64 as ⟨v725, s156, hinv156, h_v725⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 dropping he_v725 e_v725
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s156 _ _ rfl hinv156 h64 as ⟨v726, s157, hinv157, h_v726⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 h_v725 dropping
              store_step with Store.apply_rep s157 v725 v726 _ _ hinv157 h64 h_v725 h_v726 (by ns_tac) (by ns_tac) as ⟨v727, s158, hinv158, h_v727⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 h_v724 dropping h_v725 h_v726 v725 v726
              step as ⟨e_v728, he_v728⟩
              store_step with Store.builtin_spec_eq s158 e_v728 (by rw [he_v728]; rfl) h_v724 h_v727 hinv158 h64 as ⟨v728, s159, hinv159, h_v728⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v724 h_v727 he_v728 e_v728 v724 v727
              step as ⟨e_v729, he_v729⟩
              store_step with Store.builtin_spec_not s159 e_v729 (by rw [he_v729]; rfl) h_v728 hinv159 h64 as ⟨v729, s160, hinv160, h_v729⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v706 dropping h_v728 he_v729 e_v729 v728
              step as ⟨e_v730, he_v730⟩
              store_step with Store.builtin_spec_and s160 e_v730 (by rw [he_v730]; rfl) h_v706 h_v729 hinv160 h64 as ⟨v730, s161, hinv161, h_v730⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v706 h_v729 he_v730 e_v730 v706 v729
              have h_ite_v754 := (show if_49_eo__24str_5fre_5fconsume s161 v730 a0 v2 ⦃ r s' => s'.Inv ∧ s161.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_49_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s161
                rcases Store.boolean_value_term h_v730 with ⟨hx_731, hbv_731⟩ | ⟨hx_731, hbv_731⟩ | ⟨hx_731, hbv_731⟩
                · ite_branch hbv_731
                  step as ⟨e_v731, he_v731⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s161 e_v731 (by rw [he_v731]; exact empty_args) hinv161 h64 as ⟨v731, s162, hinv162, h_v731⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v730 he_v731 e_v731 v730
                  step as ⟨e_v732, he_v732⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s162 e_v732 (by rw [he_v732]; exact empty_args) hinv162 h64 as ⟨v732, s163, hinv163, h_v732⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v731 dropping he_v732 e_v732
                  step as ⟨e_v733, he_v733⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s163 e_v733 (by rw [he_v733]; rfl) h_v732 h_a0 hinv163 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v733, s164, hinv164, h_v733⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v731 dropping h_v732 he_v733 e_v733 v732
                  store_step with ih.eo__24str_5fflatten s164 v733 _ hinv164 h64 (hG.rem hrem) h_v733 as ⟨v734, s165, hinv165, h_v734⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v731 dropping h_v733 v733
                  step as ⟨e_v735, he_v735⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s165 e_v735 (by rw [he_v735]; rfl) h_v731 h_v734 hinv165 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v735, s166, hinv166, h_v735⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v731 h_v734 he_v735 e_v735 v731 v734
                  ite_done hinv166 hG with (eo_ite_true_rep _ hx_731 h_v735)
                · ite_branch hbv_731
                  step as ⟨e_v736, he_v736⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s161 e_v736 (by rw [he_v736]; exact empty_args) hinv161 h64 as ⟨v736, s162, hinv162, h_v736⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v730 he_v736 e_v736 v730
                  step as ⟨e_v737, he_v737⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s162 e_v737 (by rw [he_v737]; exact empty_args) hinv162 h64 as ⟨v737, s163, hinv163, h_v737⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v736 dropping he_v737 e_v737
                  step as ⟨e_v738, he_v738⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s163 e_v738 (by rw [he_v738]; rfl) h_v737 h_a0 hinv163 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v738, s164, hinv164, h_v738⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v736 dropping h_v737 he_v738 e_v738 v737
                  store_step with ih.eo__24str_5fflatten s164 v738 _ hinv164 h64 (hG.rem hrem) h_v738 as ⟨v739, s165, hinv165, h_v739⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v736 dropping h_v738 v738
                  step as ⟨e_v740, he_v740⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s165 e_v740 (by rw [he_v740]; rfl) h_v736 h_v739 hinv165 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v740, s166, hinv166, h_v740⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v736 h_v739 he_v740 e_v740 v736 v739
                  store_step with Store.literal_boolean_spec s166 true hinv166 h64 as ⟨v741, s167, hinv167, h_v741⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 dropping
                  store_step with ih.eo__24re_5fflatten s167 v741 v2 _ _ hinv167 h64 (hG.rem hrem) h_v741 h_v2 as ⟨v742, s168, hinv168, h_v742⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 dropping h_v741 v741
                  step as ⟨e_v743, he_v743⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s168 e_v743 (by rw [he_v743]; exact empty_args) hinv168 h64 as ⟨v743, s169, hinv169, h_v743⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v742 dropping he_v743 e_v743
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v744, s170, hinv170, h_v744⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v742 h_v743 dropping
                  store_step with Store.apply_rep s170 v743 v744 _ _ hinv170 h64 h_v743 h_v744 (by ns_tac) (by ns_tac) as ⟨v745, s171, hinv171, h_v745⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v742 dropping h_v743 h_v744 v743 v744
                  store_step with ih.eo__24re_5frev_5fmap_5frev s171 v742 v745 _ _ hinv171 h64 (hG.rem hrem) h_v742 h_v745 as ⟨v746, s172, hinv172, h_v746⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 dropping h_v742 h_v745 v742 v745
                  step as ⟨e_v747, he_v747⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s172 e_v747 (by rw [he_v747]; exact empty_args) hinv172 h64 as ⟨v747, s173, hinv173, h_v747⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v746 dropping he_v747 e_v747
                  step as ⟨e_v748, he_v748⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s173 e_v748 (by rw [he_v748]; exact empty_args) hinv173 h64 as ⟨v748, s174, hinv174, h_v748⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v746 h_v747 dropping he_v748 e_v748
                  step as ⟨e_v749, he_v749⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s174 e_v749 (by rw [he_v749]; rfl) h_v748 h_a0 hinv174 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v749, s175, hinv175, h_v749⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v746 h_v747 dropping h_v748 he_v749 e_v749 v748
                  store_step with ih.eo__24str_5fflatten s175 v749 _ hinv175 h64 (hG.rem hrem) h_v749 as ⟨v750, s176, hinv176, h_v750⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v746 h_v747 dropping h_v749 v749
                  step as ⟨e_v751, he_v751⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s176 e_v751 (by rw [he_v751]; rfl) h_v747 h_v750 hinv176 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v751, s177, hinv177, h_v751⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 h_v740 h_v746 dropping h_v747 h_v750 he_v751 e_v751 v747 v750
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s177 v740 v746 v751 _ _ _ hinv177 h64 (hG.rem hrem) h_v740 h_v746 h_v751 as ⟨v752, s178, hinv178, h_v752⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v740 h_v746 h_v751 v740 v746 v751
                  store_step with ih.eo__24str_5fmembership_5fstr s178 v752 _ hinv178 h64 (hG.rem hrem) h_v752 as ⟨v753, s179, hinv179, h_v753⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_v752 v752
                  ite_done hinv179 hG with (eo_ite_false_rep _ hx_731 h_v753)
                · ite_branch hbv_731
                  ite_stuck hinv161 hG with hx_731)
              store_step with h_ite_v754 as ⟨v754, s162, hinv162, h_v754⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v705 dropping h_ite_v754 h_v730 v730
              step as ⟨e_v755, he_v755⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s162 e_v755 (by rw [he_v755]; rfl) h_v705 h_v754 hinv162 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v755, s163, hinv163, h_v755⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v705 h_v754 he_v755 e_v755 v705 v754
              store_step with Store.literal_boolean_spec s163 true hinv163 h64 as ⟨v756, s164, hinv164, h_v756⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping
              store_step with Store.literal_boolean_spec s164 true hinv164 h64 as ⟨v757, s165, hinv165, h_v757⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping
              step as ⟨e_v758, he_v758⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s165 e_v758 (by rw [he_v758]; exact empty_args) hinv165 h64 as ⟨v758, s166, hinv166, h_v758⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping he_v758 e_v758
              step as ⟨e_v759, he_v759⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s166 e_v759 (by rw [he_v759]; exact empty_args) hinv166 h64 as ⟨v759, s167, hinv167, h_v759⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping he_v759 e_v759
              step as ⟨e_v760, he_v760⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s167 e_v760 (by rw [he_v760]; rfl) h_v759 h_a0 hinv167 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v760, s168, hinv168, h_v760⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping h_v759 he_v760 e_v760 v759
              store_step with ih.eo__24str_5fflatten s168 v760 _ hinv168 h64 (hG.rem hrem) h_v760 as ⟨v761, s169, hinv169, h_v761⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v758 dropping h_v760 v760
              step as ⟨e_v762, he_v762⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s169 e_v762 (by rw [he_v762]; rfl) h_v758 h_v761 hinv169 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v762, s170, hinv170, h_v762⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v758 h_v761 he_v762 e_v762 v758 v761
              store_step with Store.literal_boolean_spec s170 true hinv170 h64 as ⟨v763, s171, hinv171, h_v763⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping
              store_step with ih.eo__24re_5fflatten s171 v763 v2 _ _ hinv171 h64 (hG.rem hrem) h_v763 h_v2 as ⟨v764, s172, hinv172, h_v764⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping h_v763 v763
              step as ⟨e_v765, he_v765⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s172 e_v765 (by rw [he_v765]; exact empty_args) hinv172 h64 as ⟨v765, s173, hinv173, h_v765⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 dropping he_v765 e_v765
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s173 _ _ rfl hinv173 h64 as ⟨v766, s174, hinv174, h_v766⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 h_v765 dropping
              store_step with Store.apply_rep s174 v765 v766 _ _ hinv174 h64 h_v765 h_v766 (by ns_tac) (by ns_tac) as ⟨v767, s175, hinv175, h_v767⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v764 dropping h_v765 h_v766 v765 v766
              store_step with ih.eo__24re_5frev_5fmap_5frev s175 v764 v767 _ _ hinv175 h64 (hG.rem hrem) h_v764 h_v767 as ⟨v768, s176, hinv176, h_v768⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 dropping h_v764 h_v767 v764 v767
              step as ⟨e_v769, he_v769⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s176 e_v769 (by rw [he_v769]; exact empty_args) hinv176 h64 as ⟨v769, s177, hinv177, h_v769⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 dropping he_v769 e_v769
              step as ⟨e_v770, he_v770⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s177 e_v770 (by rw [he_v770]; exact empty_args) hinv177 h64 as ⟨v770, s178, hinv178, h_v770⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping he_v770 e_v770
              step as ⟨e_v771, he_v771⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s178 e_v771 (by rw [he_v771]; rfl) h_v770 h_a0 hinv178 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v771, s179, hinv179, h_v771⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping h_v770 he_v771 e_v771 v770
              store_step with ih.eo__24str_5fflatten s179 v771 _ hinv179 h64 (hG.rem hrem) h_v771 as ⟨v772, s180, hinv180, h_v772⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 h_v769 dropping h_v771 v771
              step as ⟨e_v773, he_v773⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s180 e_v773 (by rw [he_v773]; rfl) h_v769 h_v772 hinv180 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v773, s181, hinv181, h_v773⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v762 h_v768 dropping h_v769 h_v772 he_v773 e_v773 v769 v772
              store_step with ih.eo__24str_5fre_5fconsume_5frec s181 v762 v768 v773 _ _ _ hinv181 h64 (hG.rem hrem) h_v762 h_v768 h_v773 as ⟨v774, s182, hinv182, h_v774⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v762 h_v768 h_v773 v762 v768 v773
              store_step with ih.eo__24str_5fmembership_5fre s182 v774 _ hinv182 h64 (hG.rem hrem) h_v774 as ⟨v775, s183, hinv183, h_v775⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v774 v774
              step as ⟨e_v776, he_v776⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s183 e_v776 (by rw [he_v776]; exact empty_args) hinv183 h64 as ⟨v776, s184, hinv184, h_v776⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 dropping he_v776 e_v776
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s184 _ _ rfl hinv184 h64 as ⟨v777, s185, hinv185, h_v777⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 h_v776 dropping
              store_step with Store.apply_rep s185 v776 v777 _ _ hinv185 h64 h_v776 h_v777 (by ns_tac) (by ns_tac) as ⟨v778, s186, hinv186, h_v778⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 h_v775 dropping h_v776 h_v777 v776 v777
              step as ⟨e_v779, he_v779⟩
              store_step with Store.builtin_spec_eq s186 e_v779 (by rw [he_v779]; rfl) h_v775 h_v778 hinv186 h64 as ⟨v779, s187, hinv187, h_v779⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v775 h_v778 he_v779 e_v779 v775 v778
              step as ⟨e_v780, he_v780⟩
              store_step with Store.builtin_spec_not s187 e_v780 (by rw [he_v780]; rfl) h_v779 hinv187 h64 as ⟨v780, s188, hinv188, h_v780⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v757 dropping h_v779 he_v780 e_v780 v779
              step as ⟨e_v781, he_v781⟩
              store_step with Store.builtin_spec_and s188 e_v781 (by rw [he_v781]; rfl) h_v757 h_v780 hinv188 h64 as ⟨v781, s189, hinv189, h_v781⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v757 h_v780 he_v781 e_v781 v757 v780
              have h_ite_v806 := (show if_51_eo__24str_5fre_5fconsume s189 v781 v2 a0 ⦃ r s' => s'.Inv ∧ s189.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_51_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s189
                rcases Store.boolean_value_term h_v781 with ⟨hx_782, hbv_782⟩ | ⟨hx_782, hbv_782⟩ | ⟨hx_782, hbv_782⟩
                · ite_branch hbv_782
                  store_step with Store.literal_boolean_spec s189 true hinv189 h64 as ⟨v782, s190, hinv190, h_v782⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v781 v781
                  store_step with ih.eo__24re_5fflatten s190 v782 v2 _ _ hinv190 h64 (hG.rem hrem) h_v782 h_v2 as ⟨v783, s191, hinv191, h_v783⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v782 v782
                  step as ⟨e_v784, he_v784⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s191 e_v784 (by rw [he_v784]; exact empty_args) hinv191 h64 as ⟨v784, s192, hinv192, h_v784⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v783 dropping he_v784 e_v784
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s192 _ _ rfl hinv192 h64 as ⟨v785, s193, hinv193, h_v785⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v783 h_v784 dropping
                  store_step with Store.apply_rep s193 v784 v785 _ _ hinv193 h64 h_v784 h_v785 (by ns_tac) (by ns_tac) as ⟨v786, s194, hinv194, h_v786⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v783 dropping h_v784 h_v785 v784 v785
                  store_step with ih.eo__24re_5frev_5fmap_5frev s194 v783 v786 _ _ hinv194 h64 (hG.rem hrem) h_v783 h_v786 as ⟨v787, s195, hinv195, h_v787⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v783 h_v786 v783 v786
                  ite_done hinv195 hG with (eo_ite_true_rep _ hx_782 h_v787)
                · ite_branch hbv_782
                  step as ⟨e_v788, he_v788⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s189 e_v788 (by rw [he_v788]; exact empty_args) hinv189 h64 as ⟨v788, s190, hinv190, h_v788⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v781 he_v788 e_v788 v781
                  step as ⟨e_v789, he_v789⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s190 e_v789 (by rw [he_v789]; exact empty_args) hinv190 h64 as ⟨v789, s191, hinv191, h_v789⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v788 dropping he_v789 e_v789
                  step as ⟨e_v790, he_v790⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s191 e_v790 (by rw [he_v790]; rfl) h_v789 h_a0 hinv191 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v790, s192, hinv192, h_v790⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v788 dropping h_v789 he_v790 e_v790 v789
                  store_step with ih.eo__24str_5fflatten s192 v790 _ hinv192 h64 (hG.rem hrem) h_v790 as ⟨v791, s193, hinv193, h_v791⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v788 dropping h_v790 v790
                  step as ⟨e_v792, he_v792⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s193 e_v792 (by rw [he_v792]; rfl) h_v788 h_v791 hinv193 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v792, s194, hinv194, h_v792⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v788 h_v791 he_v792 e_v792 v788 v791
                  store_step with Store.literal_boolean_spec s194 true hinv194 h64 as ⟨v793, s195, hinv195, h_v793⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 dropping
                  store_step with ih.eo__24re_5fflatten s195 v793 v2 _ _ hinv195 h64 (hG.rem hrem) h_v793 h_v2 as ⟨v794, s196, hinv196, h_v794⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 dropping h_v793 v793
                  step as ⟨e_v795, he_v795⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s196 e_v795 (by rw [he_v795]; exact empty_args) hinv196 h64 as ⟨v795, s197, hinv197, h_v795⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v794 dropping he_v795 e_v795
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s197 _ _ rfl hinv197 h64 as ⟨v796, s198, hinv198, h_v796⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v794 h_v795 dropping
                  store_step with Store.apply_rep s198 v795 v796 _ _ hinv198 h64 h_v795 h_v796 (by ns_tac) (by ns_tac) as ⟨v797, s199, hinv199, h_v797⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v794 dropping h_v795 h_v796 v795 v796
                  store_step with ih.eo__24re_5frev_5fmap_5frev s199 v794 v797 _ _ hinv199 h64 (hG.rem hrem) h_v794 h_v797 as ⟨v798, s200, hinv200, h_v798⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 dropping h_v794 h_v797 v794 v797
                  step as ⟨e_v799, he_v799⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s200 e_v799 (by rw [he_v799]; exact empty_args) hinv200 h64 as ⟨v799, s201, hinv201, h_v799⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v798 dropping he_v799 e_v799
                  step as ⟨e_v800, he_v800⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s201 e_v800 (by rw [he_v800]; exact empty_args) hinv201 h64 as ⟨v800, s202, hinv202, h_v800⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v798 h_v799 dropping he_v800 e_v800
                  step as ⟨e_v801, he_v801⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s202 e_v801 (by rw [he_v801]; rfl) h_v800 h_a0 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v801, s203, hinv203, h_v801⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v798 h_v799 dropping h_v800 he_v801 e_v801 v800
                  store_step with ih.eo__24str_5fflatten s203 v801 _ hinv203 h64 (hG.rem hrem) h_v801 as ⟨v802, s204, hinv204, h_v802⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v798 h_v799 dropping h_v801 v801
                  step as ⟨e_v803, he_v803⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s204 e_v803 (by rw [he_v803]; rfl) h_v799 h_v802 hinv204 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v803, s205, hinv205, h_v803⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 h_v792 h_v798 dropping h_v799 h_v802 he_v803 e_v803 v799 v802
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s205 v792 v798 v803 _ _ _ hinv205 h64 (hG.rem hrem) h_v792 h_v798 h_v803 as ⟨v804, s206, hinv206, h_v804⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v792 h_v798 h_v803 v792 v798 v803
                  store_step with ih.eo__24str_5fmembership_5fre s206 v804 _ hinv206 h64 (hG.rem hrem) h_v804 as ⟨v805, s207, hinv207, h_v805⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_v804 v804
                  ite_done hinv207 hG with (eo_ite_false_rep _ hx_782 h_v805)
                · ite_branch hbv_782
                  ite_stuck hinv189 hG with hx_782)
              store_step with h_ite_v806 as ⟨v806, s190, hinv190, h_v806⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v756 dropping h_ite_v806 h_v781 v781
              store_step with ih.eo__24re_5fflatten s190 v756 v806 _ _ hinv190 h64 (hG.rem hrem) h_v756 h_v806 as ⟨v807, s191, hinv191, h_v807⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping h_v756 h_v806 v756 v806
              step as ⟨e_v808, he_v808⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s191 e_v808 (by rw [he_v808]; exact empty_args) hinv191 h64 as ⟨v808, s192, hinv192, h_v808⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 dropping he_v808 e_v808
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s192 _ _ rfl hinv192 h64 as ⟨v809, s193, hinv193, h_v809⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 h_v808 dropping
              store_step with Store.apply_rep s193 v808 v809 _ _ hinv193 h64 h_v808 h_v809 (by ns_tac) (by ns_tac) as ⟨v810, s194, hinv194, h_v810⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v807 dropping h_v808 h_v809 v808 v809
              store_step with ih.eo__24re_5frev_5fmap_5frev s194 v807 v810 _ _ hinv194 h64 (hG.rem hrem) h_v807 h_v810 as ⟨v811, s195, hinv195, h_v811⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 dropping h_v807 h_v810 v807 v810
              step as ⟨e_v812, he_v812⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s195 e_v812 (by rw [he_v812]; exact empty_args) hinv195 h64 as ⟨v812, s196, hinv196, h_v812⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 dropping he_v812 e_v812
              store_step with Store.literal_boolean_spec s196 true hinv196 h64 as ⟨v813, s197, hinv197, h_v813⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping
              step as ⟨e_v814, he_v814⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s197 e_v814 (by rw [he_v814]; exact empty_args) hinv197 h64 as ⟨v814, s198, hinv198, h_v814⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping he_v814 e_v814
              step as ⟨e_v815, he_v815⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s198 e_v815 (by rw [he_v815]; exact empty_args) hinv198 h64 as ⟨v815, s199, hinv199, h_v815⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping he_v815 e_v815
              step as ⟨e_v816, he_v816⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s199 e_v816 (by rw [he_v816]; rfl) h_v815 h_a0 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v816, s200, hinv200, h_v816⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping h_v815 he_v816 e_v816 v815
              store_step with ih.eo__24str_5fflatten s200 v816 _ hinv200 h64 (hG.rem hrem) h_v816 as ⟨v817, s201, hinv201, h_v817⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v814 dropping h_v816 v816
              step as ⟨e_v818, he_v818⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s201 e_v818 (by rw [he_v818]; rfl) h_v814 h_v817 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v818, s202, hinv202, h_v818⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v814 h_v817 he_v818 e_v818 v814 v817
              store_step with Store.literal_boolean_spec s202 true hinv202 h64 as ⟨v819, s203, hinv203, h_v819⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping
              store_step with ih.eo__24re_5fflatten s203 v819 v2 _ _ hinv203 h64 (hG.rem hrem) h_v819 h_v2 as ⟨v820, s204, hinv204, h_v820⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping h_v819 v819
              step as ⟨e_v821, he_v821⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s204 e_v821 (by rw [he_v821]; exact empty_args) hinv204 h64 as ⟨v821, s205, hinv205, h_v821⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 dropping he_v821 e_v821
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s205 _ _ rfl hinv205 h64 as ⟨v822, s206, hinv206, h_v822⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 h_v821 dropping
              store_step with Store.apply_rep s206 v821 v822 _ _ hinv206 h64 h_v821 h_v822 (by ns_tac) (by ns_tac) as ⟨v823, s207, hinv207, h_v823⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v820 dropping h_v821 h_v822 v821 v822
              store_step with ih.eo__24re_5frev_5fmap_5frev s207 v820 v823 _ _ hinv207 h64 (hG.rem hrem) h_v820 h_v823 as ⟨v824, s208, hinv208, h_v824⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 dropping h_v820 h_v823 v820 v823
              step as ⟨e_v825, he_v825⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s208 e_v825 (by rw [he_v825]; exact empty_args) hinv208 h64 as ⟨v825, s209, hinv209, h_v825⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 dropping he_v825 e_v825
              step as ⟨e_v826, he_v826⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s209 e_v826 (by rw [he_v826]; exact empty_args) hinv209 h64 as ⟨v826, s210, hinv210, h_v826⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping he_v826 e_v826
              step as ⟨e_v827, he_v827⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s210 e_v827 (by rw [he_v827]; rfl) h_v826 h_a0 hinv210 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v827, s211, hinv211, h_v827⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping h_v826 he_v827 e_v827 v826
              store_step with ih.eo__24str_5fflatten s211 v827 _ hinv211 h64 (hG.rem hrem) h_v827 as ⟨v828, s212, hinv212, h_v828⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 h_v825 dropping h_v827 v827
              step as ⟨e_v829, he_v829⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s212 e_v829 (by rw [he_v829]; rfl) h_v825 h_v828 hinv212 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v829, s213, hinv213, h_v829⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v818 h_v824 dropping h_v825 h_v828 he_v829 e_v829 v825 v828
              store_step with ih.eo__24str_5fre_5fconsume_5frec s213 v818 v824 v829 _ _ _ hinv213 h64 (hG.rem hrem) h_v818 h_v824 h_v829 as ⟨v830, s214, hinv214, h_v830⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v818 h_v824 h_v829 v818 v824 v829
              store_step with ih.eo__24str_5fmembership_5fre s214 v830 _ hinv214 h64 (hG.rem hrem) h_v830 as ⟨v831, s215, hinv215, h_v831⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v830 v830
              step as ⟨e_v832, he_v832⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s215 e_v832 (by rw [he_v832]; exact empty_args) hinv215 h64 as ⟨v832, s216, hinv216, h_v832⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 dropping he_v832 e_v832
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s216 _ _ rfl hinv216 h64 as ⟨v833, s217, hinv217, h_v833⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 h_v832 dropping
              store_step with Store.apply_rep s217 v832 v833 _ _ hinv217 h64 h_v832 h_v833 (by ns_tac) (by ns_tac) as ⟨v834, s218, hinv218, h_v834⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 h_v831 dropping h_v832 h_v833 v832 v833
              step as ⟨e_v835, he_v835⟩
              store_step with Store.builtin_spec_eq s218 e_v835 (by rw [he_v835]; rfl) h_v831 h_v834 hinv218 h64 as ⟨v835, s219, hinv219, h_v835⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v831 h_v834 he_v835 e_v835 v831 v834
              step as ⟨e_v836, he_v836⟩
              store_step with Store.builtin_spec_not s219 e_v836 (by rw [he_v836]; rfl) h_v835 hinv219 h64 as ⟨v836, s220, hinv220, h_v836⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v813 dropping h_v835 he_v836 e_v836 v835
              step as ⟨e_v837, he_v837⟩
              store_step with Store.builtin_spec_and s220 e_v837 (by rw [he_v837]; rfl) h_v813 h_v836 hinv220 h64 as ⟨v837, s221, hinv221, h_v837⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v813 h_v836 he_v837 e_v837 v813 v836
              have h_ite_v861 := (show if_53_eo__24str_5fre_5fconsume s221 v837 a0 v2 ⦃ r s' => s'.Inv ∧ s221.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_53_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s221
                rcases Store.boolean_value_term h_v837 with ⟨hx_838, hbv_838⟩ | ⟨hx_838, hbv_838⟩ | ⟨hx_838, hbv_838⟩
                · ite_branch hbv_838
                  step as ⟨e_v838, he_v838⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s221 e_v838 (by rw [he_v838]; exact empty_args) hinv221 h64 as ⟨v838, s222, hinv222, h_v838⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v837 he_v838 e_v838 v837
                  step as ⟨e_v839, he_v839⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s222 e_v839 (by rw [he_v839]; exact empty_args) hinv222 h64 as ⟨v839, s223, hinv223, h_v839⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v838 dropping he_v839 e_v839
                  step as ⟨e_v840, he_v840⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v840 (by rw [he_v840]; rfl) h_v839 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v840, s224, hinv224, h_v840⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v838 dropping h_v839 he_v840 e_v840 v839
                  store_step with ih.eo__24str_5fflatten s224 v840 _ hinv224 h64 (hG.rem hrem) h_v840 as ⟨v841, s225, hinv225, h_v841⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v838 dropping h_v840 v840
                  step as ⟨e_v842, he_v842⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v842 (by rw [he_v842]; rfl) h_v838 h_v841 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v842, s226, hinv226, h_v842⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v838 h_v841 he_v842 e_v842 v838 v841
                  ite_done hinv226 hG with (eo_ite_true_rep _ hx_838 h_v842)
                · ite_branch hbv_838
                  step as ⟨e_v843, he_v843⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s221 e_v843 (by rw [he_v843]; exact empty_args) hinv221 h64 as ⟨v843, s222, hinv222, h_v843⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v837 he_v843 e_v843 v837
                  step as ⟨e_v844, he_v844⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s222 e_v844 (by rw [he_v844]; exact empty_args) hinv222 h64 as ⟨v844, s223, hinv223, h_v844⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v843 dropping he_v844 e_v844
                  step as ⟨e_v845, he_v845⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s223 e_v845 (by rw [he_v845]; rfl) h_v844 h_a0 hinv223 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v845, s224, hinv224, h_v845⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v843 dropping h_v844 he_v845 e_v845 v844
                  store_step with ih.eo__24str_5fflatten s224 v845 _ hinv224 h64 (hG.rem hrem) h_v845 as ⟨v846, s225, hinv225, h_v846⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v843 dropping h_v845 v845
                  step as ⟨e_v847, he_v847⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s225 e_v847 (by rw [he_v847]; rfl) h_v843 h_v846 hinv225 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v847, s226, hinv226, h_v847⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v843 h_v846 he_v847 e_v847 v843 v846
                  store_step with Store.literal_boolean_spec s226 true hinv226 h64 as ⟨v848, s227, hinv227, h_v848⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 dropping
                  store_step with ih.eo__24re_5fflatten s227 v848 v2 _ _ hinv227 h64 (hG.rem hrem) h_v848 h_v2 as ⟨v849, s228, hinv228, h_v849⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 dropping h_v848 v848
                  step as ⟨e_v850, he_v850⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s228 e_v850 (by rw [he_v850]; exact empty_args) hinv228 h64 as ⟨v850, s229, hinv229, h_v850⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v849 dropping he_v850 e_v850
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s229 _ _ rfl hinv229 h64 as ⟨v851, s230, hinv230, h_v851⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v849 h_v850 dropping
                  store_step with Store.apply_rep s230 v850 v851 _ _ hinv230 h64 h_v850 h_v851 (by ns_tac) (by ns_tac) as ⟨v852, s231, hinv231, h_v852⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v849 dropping h_v850 h_v851 v850 v851
                  store_step with ih.eo__24re_5frev_5fmap_5frev s231 v849 v852 _ _ hinv231 h64 (hG.rem hrem) h_v849 h_v852 as ⟨v853, s232, hinv232, h_v853⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 dropping h_v849 h_v852 v849 v852
                  step as ⟨e_v854, he_v854⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s232 e_v854 (by rw [he_v854]; exact empty_args) hinv232 h64 as ⟨v854, s233, hinv233, h_v854⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v853 dropping he_v854 e_v854
                  step as ⟨e_v855, he_v855⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s233 e_v855 (by rw [he_v855]; exact empty_args) hinv233 h64 as ⟨v855, s234, hinv234, h_v855⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v853 h_v854 dropping he_v855 e_v855
                  step as ⟨e_v856, he_v856⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s234 e_v856 (by rw [he_v856]; rfl) h_v855 h_a0 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v856, s235, hinv235, h_v856⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v853 h_v854 dropping h_v855 he_v856 e_v856 v855
                  store_step with ih.eo__24str_5fflatten s235 v856 _ hinv235 h64 (hG.rem hrem) h_v856 as ⟨v857, s236, hinv236, h_v857⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v853 h_v854 dropping h_v856 v856
                  step as ⟨e_v858, he_v858⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s236 e_v858 (by rw [he_v858]; rfl) h_v854 h_v857 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v858, s237, hinv237, h_v858⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 h_v847 h_v853 dropping h_v854 h_v857 he_v858 e_v858 v854 v857
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s237 v847 v853 v858 _ _ _ hinv237 h64 (hG.rem hrem) h_v847 h_v853 h_v858 as ⟨v859, s238, hinv238, h_v859⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v847 h_v853 h_v858 v847 v853 v858
                  store_step with ih.eo__24str_5fmembership_5fstr s238 v859 _ hinv238 h64 (hG.rem hrem) h_v859 as ⟨v860, s239, hinv239, h_v860⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_v859 v859
                  ite_done hinv239 hG with (eo_ite_false_rep _ hx_838 h_v860)
                · ite_branch hbv_838
                  ite_stuck hinv221 hG with hx_838)
              store_step with h_ite_v861 as ⟨v861, s222, hinv222, h_v861⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 h_v812 dropping h_ite_v861 h_v837 v837
              step as ⟨e_v862, he_v862⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s222 e_v862 (by rw [he_v862]; rfl) h_v812 h_v861 hinv222 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v862, s223, hinv223, h_v862⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 h_v755 h_v811 dropping h_v812 h_v861 he_v862 e_v862 v812 v861
              store_step with ih.eo__24str_5fre_5fconsume_5frec s223 v755 v811 v862 _ _ _ hinv223 h64 (hG.rem hrem) h_v755 h_v811 h_v862 as ⟨v863, s224, hinv224, h_v863⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v755 h_v811 h_v862 v755 v811 v862
              store_step with ih.eo__24str_5fmembership_5fstr s224 v863 _ hinv224 h64 (hG.rem hrem) h_v863 as ⟨v864, s225, hinv225, h_v864⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v863 v863
              store_step with ih.eo__24str_5fcollect s225 v864 _ hinv225 h64 (hG.rem hrem) h_v864 as ⟨v865, s226, hinv226, h_v865⟩ growing hG carrying h_a0 h_v2 h_v703 h_v704 dropping h_v864 v864
              step as ⟨e_v866, he_v866⟩
              store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s226 e_v866 (by rw [he_v866]; rfl) h_v704 h_v865 hinv226 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v866, s227, hinv227, h_v866⟩ growing hG carrying h_a0 h_v2 h_v703 dropping h_v704 h_v865 he_v866 e_v866 v704 v865
              store_step with Store.apply_mk_rep s227 v703 v866 _ _ hinv227 h64 h_v703 h_v866 as ⟨v867, s228, hinv228, h_v867⟩ growing hG carrying h_a0 h_v2 dropping h_v703 h_v866 v703 v866
              step as ⟨e_v868, he_v868⟩
              store_step with CtorSpec.eo_re_2e_2b_2b.construct s228 e_v868 (by rw [he_v868]; exact empty_args) hinv228 h64 as ⟨v868, s229, hinv229, h_v868⟩ growing hG carrying h_a0 h_v2 h_v867 dropping he_v868 e_v868
              store_step with Store.literal_boolean_spec s229 true hinv229 h64 as ⟨v869, s230, hinv230, h_v869⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 dropping
              step as ⟨e_v870, he_v870⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s230 e_v870 (by rw [he_v870]; exact empty_args) hinv230 h64 as ⟨v870, s231, hinv231, h_v870⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping he_v870 e_v870
              store_step with Store.literal_boolean_spec s231 true hinv231 h64 as ⟨v871, s232, hinv232, h_v871⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping
              step as ⟨e_v872, he_v872⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s232 e_v872 (by rw [he_v872]; exact empty_args) hinv232 h64 as ⟨v872, s233, hinv233, h_v872⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping he_v872 e_v872
              step as ⟨e_v873, he_v873⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s233 e_v873 (by rw [he_v873]; exact empty_args) hinv233 h64 as ⟨v873, s234, hinv234, h_v873⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping he_v873 e_v873
              step as ⟨e_v874, he_v874⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s234 e_v874 (by rw [he_v874]; rfl) h_v873 h_a0 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v874, s235, hinv235, h_v874⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping h_v873 he_v874 e_v874 v873
              store_step with ih.eo__24str_5fflatten s235 v874 _ hinv235 h64 (hG.rem hrem) h_v874 as ⟨v875, s236, hinv236, h_v875⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v872 dropping h_v874 v874
              step as ⟨e_v876, he_v876⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s236 e_v876 (by rw [he_v876]; rfl) h_v872 h_v875 hinv236 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v876, s237, hinv237, h_v876⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v872 h_v875 he_v876 e_v876 v872 v875
              store_step with Store.literal_boolean_spec s237 true hinv237 h64 as ⟨v877, s238, hinv238, h_v877⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping
              store_step with ih.eo__24re_5fflatten s238 v877 v2 _ _ hinv238 h64 (hG.rem hrem) h_v877 h_v2 as ⟨v878, s239, hinv239, h_v878⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping h_v877 v877
              step as ⟨e_v879, he_v879⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s239 e_v879 (by rw [he_v879]; exact empty_args) hinv239 h64 as ⟨v879, s240, hinv240, h_v879⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 dropping he_v879 e_v879
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s240 _ _ rfl hinv240 h64 as ⟨v880, s241, hinv241, h_v880⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 h_v879 dropping
              store_step with Store.apply_rep s241 v879 v880 _ _ hinv241 h64 h_v879 h_v880 (by ns_tac) (by ns_tac) as ⟨v881, s242, hinv242, h_v881⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v878 dropping h_v879 h_v880 v879 v880
              store_step with ih.eo__24re_5frev_5fmap_5frev s242 v878 v881 _ _ hinv242 h64 (hG.rem hrem) h_v878 h_v881 as ⟨v882, s243, hinv243, h_v882⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 dropping h_v878 h_v881 v878 v881
              step as ⟨e_v883, he_v883⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s243 e_v883 (by rw [he_v883]; exact empty_args) hinv243 h64 as ⟨v883, s244, hinv244, h_v883⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 dropping he_v883 e_v883
              step as ⟨e_v884, he_v884⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s244 e_v884 (by rw [he_v884]; exact empty_args) hinv244 h64 as ⟨v884, s245, hinv245, h_v884⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping he_v884 e_v884
              step as ⟨e_v885, he_v885⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s245 e_v885 (by rw [he_v885]; rfl) h_v884 h_a0 hinv245 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v885, s246, hinv246, h_v885⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping h_v884 he_v885 e_v885 v884
              store_step with ih.eo__24str_5fflatten s246 v885 _ hinv246 h64 (hG.rem hrem) h_v885 as ⟨v886, s247, hinv247, h_v886⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 h_v883 dropping h_v885 v885
              step as ⟨e_v887, he_v887⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s247 e_v887 (by rw [he_v887]; rfl) h_v883 h_v886 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v887, s248, hinv248, h_v887⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v876 h_v882 dropping h_v883 h_v886 he_v887 e_v887 v883 v886
              store_step with ih.eo__24str_5fre_5fconsume_5frec s248 v876 v882 v887 _ _ _ hinv248 h64 (hG.rem hrem) h_v876 h_v882 h_v887 as ⟨v888, s249, hinv249, h_v888⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v876 h_v882 h_v887 v876 v882 v887
              store_step with ih.eo__24str_5fmembership_5fre s249 v888 _ hinv249 h64 (hG.rem hrem) h_v888 as ⟨v889, s250, hinv250, h_v889⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v888 v888
              step as ⟨e_v890, he_v890⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s250 e_v890 (by rw [he_v890]; exact empty_args) hinv250 h64 as ⟨v890, s251, hinv251, h_v890⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 dropping he_v890 e_v890
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s251 _ _ rfl hinv251 h64 as ⟨v891, s252, hinv252, h_v891⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 h_v890 dropping
              store_step with Store.apply_rep s252 v890 v891 _ _ hinv252 h64 h_v890 h_v891 (by ns_tac) (by ns_tac) as ⟨v892, s253, hinv253, h_v892⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 h_v889 dropping h_v890 h_v891 v890 v891
              step as ⟨e_v893, he_v893⟩
              store_step with Store.builtin_spec_eq s253 e_v893 (by rw [he_v893]; rfl) h_v889 h_v892 hinv253 h64 as ⟨v893, s254, hinv254, h_v893⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v889 h_v892 he_v893 e_v893 v889 v892
              step as ⟨e_v894, he_v894⟩
              store_step with Store.builtin_spec_not s254 e_v894 (by rw [he_v894]; rfl) h_v893 hinv254 h64 as ⟨v894, s255, hinv255, h_v894⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v871 dropping h_v893 he_v894 e_v894 v893
              step as ⟨e_v895, he_v895⟩
              store_step with Store.builtin_spec_and s255 e_v895 (by rw [he_v895]; rfl) h_v871 h_v894 hinv255 h64 as ⟨v895, s256, hinv256, h_v895⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v871 h_v894 he_v895 e_v895 v871 v894
              have h_ite_v919 := (show if_55_eo__24str_5fre_5fconsume s256 v895 a0 v2 ⦃ r s' => s'.Inv ∧ s256.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_55_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s256
                rcases Store.boolean_value_term h_v895 with ⟨hx_896, hbv_896⟩ | ⟨hx_896, hbv_896⟩ | ⟨hx_896, hbv_896⟩
                · ite_branch hbv_896
                  step as ⟨e_v896, he_v896⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s256 e_v896 (by rw [he_v896]; exact empty_args) hinv256 h64 as ⟨v896, s257, hinv257, h_v896⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v895 he_v896 e_v896 v895
                  step as ⟨e_v897, he_v897⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s257 e_v897 (by rw [he_v897]; exact empty_args) hinv257 h64 as ⟨v897, s258, hinv258, h_v897⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v896 dropping he_v897 e_v897
                  step as ⟨e_v898, he_v898⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s258 e_v898 (by rw [he_v898]; rfl) h_v897 h_a0 hinv258 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v898, s259, hinv259, h_v898⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v896 dropping h_v897 he_v898 e_v898 v897
                  store_step with ih.eo__24str_5fflatten s259 v898 _ hinv259 h64 (hG.rem hrem) h_v898 as ⟨v899, s260, hinv260, h_v899⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v896 dropping h_v898 v898
                  step as ⟨e_v900, he_v900⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s260 e_v900 (by rw [he_v900]; rfl) h_v896 h_v899 hinv260 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v900, s261, hinv261, h_v900⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v896 h_v899 he_v900 e_v900 v896 v899
                  ite_done hinv261 hG with (eo_ite_true_rep _ hx_896 h_v900)
                · ite_branch hbv_896
                  step as ⟨e_v901, he_v901⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s256 e_v901 (by rw [he_v901]; exact empty_args) hinv256 h64 as ⟨v901, s257, hinv257, h_v901⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v895 he_v901 e_v901 v895
                  step as ⟨e_v902, he_v902⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s257 e_v902 (by rw [he_v902]; exact empty_args) hinv257 h64 as ⟨v902, s258, hinv258, h_v902⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v901 dropping he_v902 e_v902
                  step as ⟨e_v903, he_v903⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s258 e_v903 (by rw [he_v903]; rfl) h_v902 h_a0 hinv258 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v903, s259, hinv259, h_v903⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v901 dropping h_v902 he_v903 e_v903 v902
                  store_step with ih.eo__24str_5fflatten s259 v903 _ hinv259 h64 (hG.rem hrem) h_v903 as ⟨v904, s260, hinv260, h_v904⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v901 dropping h_v903 v903
                  step as ⟨e_v905, he_v905⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s260 e_v905 (by rw [he_v905]; rfl) h_v901 h_v904 hinv260 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v905, s261, hinv261, h_v905⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v901 h_v904 he_v905 e_v905 v901 v904
                  store_step with Store.literal_boolean_spec s261 true hinv261 h64 as ⟨v906, s262, hinv262, h_v906⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 dropping
                  store_step with ih.eo__24re_5fflatten s262 v906 v2 _ _ hinv262 h64 (hG.rem hrem) h_v906 h_v2 as ⟨v907, s263, hinv263, h_v907⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 dropping h_v906 v906
                  step as ⟨e_v908, he_v908⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s263 e_v908 (by rw [he_v908]; exact empty_args) hinv263 h64 as ⟨v908, s264, hinv264, h_v908⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v907 dropping he_v908 e_v908
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v909, s265, hinv265, h_v909⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v907 h_v908 dropping
                  store_step with Store.apply_rep s265 v908 v909 _ _ hinv265 h64 h_v908 h_v909 (by ns_tac) (by ns_tac) as ⟨v910, s266, hinv266, h_v910⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v907 dropping h_v908 h_v909 v908 v909
                  store_step with ih.eo__24re_5frev_5fmap_5frev s266 v907 v910 _ _ hinv266 h64 (hG.rem hrem) h_v907 h_v910 as ⟨v911, s267, hinv267, h_v911⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 dropping h_v907 h_v910 v907 v910
                  step as ⟨e_v912, he_v912⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s267 e_v912 (by rw [he_v912]; exact empty_args) hinv267 h64 as ⟨v912, s268, hinv268, h_v912⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v911 dropping he_v912 e_v912
                  step as ⟨e_v913, he_v913⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s268 e_v913 (by rw [he_v913]; exact empty_args) hinv268 h64 as ⟨v913, s269, hinv269, h_v913⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v911 h_v912 dropping he_v913 e_v913
                  step as ⟨e_v914, he_v914⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s269 e_v914 (by rw [he_v914]; rfl) h_v913 h_a0 hinv269 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v914, s270, hinv270, h_v914⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v911 h_v912 dropping h_v913 he_v914 e_v914 v913
                  store_step with ih.eo__24str_5fflatten s270 v914 _ hinv270 h64 (hG.rem hrem) h_v914 as ⟨v915, s271, hinv271, h_v915⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v911 h_v912 dropping h_v914 v914
                  step as ⟨e_v916, he_v916⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s271 e_v916 (by rw [he_v916]; rfl) h_v912 h_v915 hinv271 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v916, s272, hinv272, h_v916⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 h_v905 h_v911 dropping h_v912 h_v915 he_v916 e_v916 v912 v915
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s272 v905 v911 v916 _ _ _ hinv272 h64 (hG.rem hrem) h_v905 h_v911 h_v916 as ⟨v917, s273, hinv273, h_v917⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v905 h_v911 h_v916 v905 v911 v916
                  store_step with ih.eo__24str_5fmembership_5fstr s273 v917 _ hinv273 h64 (hG.rem hrem) h_v917 as ⟨v918, s274, hinv274, h_v918⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_v917 v917
                  ite_done hinv274 hG with (eo_ite_false_rep _ hx_896 h_v918)
                · ite_branch hbv_896
                  ite_stuck hinv256 hG with hx_896)
              store_step with h_ite_v919 as ⟨v919, s257, hinv257, h_v919⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v870 dropping h_ite_v919 h_v895 v895
              step as ⟨e_v920, he_v920⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s257 e_v920 (by rw [he_v920]; rfl) h_v870 h_v919 hinv257 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v920, s258, hinv258, h_v920⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping h_v870 h_v919 he_v920 e_v920 v870 v919
              store_step with Store.literal_boolean_spec s258 true hinv258 h64 as ⟨v921, s259, hinv259, h_v921⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping
              store_step with Store.literal_boolean_spec s259 true hinv259 h64 as ⟨v922, s260, hinv260, h_v922⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping
              step as ⟨e_v923, he_v923⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s260 e_v923 (by rw [he_v923]; exact empty_args) hinv260 h64 as ⟨v923, s261, hinv261, h_v923⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping he_v923 e_v923
              step as ⟨e_v924, he_v924⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s261 e_v924 (by rw [he_v924]; exact empty_args) hinv261 h64 as ⟨v924, s262, hinv262, h_v924⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping he_v924 e_v924
              step as ⟨e_v925, he_v925⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s262 e_v925 (by rw [he_v925]; rfl) h_v924 h_a0 hinv262 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v925, s263, hinv263, h_v925⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping h_v924 he_v925 e_v925 v924
              store_step with ih.eo__24str_5fflatten s263 v925 _ hinv263 h64 (hG.rem hrem) h_v925 as ⟨v926, s264, hinv264, h_v926⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v923 dropping h_v925 v925
              step as ⟨e_v927, he_v927⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s264 e_v927 (by rw [he_v927]; rfl) h_v923 h_v926 hinv264 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v927, s265, hinv265, h_v927⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v923 h_v926 he_v927 e_v927 v923 v926
              store_step with Store.literal_boolean_spec s265 true hinv265 h64 as ⟨v928, s266, hinv266, h_v928⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping
              store_step with ih.eo__24re_5fflatten s266 v928 v2 _ _ hinv266 h64 (hG.rem hrem) h_v928 h_v2 as ⟨v929, s267, hinv267, h_v929⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping h_v928 v928
              step as ⟨e_v930, he_v930⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s267 e_v930 (by rw [he_v930]; exact empty_args) hinv267 h64 as ⟨v930, s268, hinv268, h_v930⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 dropping he_v930 e_v930
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s268 _ _ rfl hinv268 h64 as ⟨v931, s269, hinv269, h_v931⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 h_v930 dropping
              store_step with Store.apply_rep s269 v930 v931 _ _ hinv269 h64 h_v930 h_v931 (by ns_tac) (by ns_tac) as ⟨v932, s270, hinv270, h_v932⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v929 dropping h_v930 h_v931 v930 v931
              store_step with ih.eo__24re_5frev_5fmap_5frev s270 v929 v932 _ _ hinv270 h64 (hG.rem hrem) h_v929 h_v932 as ⟨v933, s271, hinv271, h_v933⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 dropping h_v929 h_v932 v929 v932
              step as ⟨e_v934, he_v934⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s271 e_v934 (by rw [he_v934]; exact empty_args) hinv271 h64 as ⟨v934, s272, hinv272, h_v934⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 dropping he_v934 e_v934
              step as ⟨e_v935, he_v935⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s272 e_v935 (by rw [he_v935]; exact empty_args) hinv272 h64 as ⟨v935, s273, hinv273, h_v935⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping he_v935 e_v935
              step as ⟨e_v936, he_v936⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s273 e_v936 (by rw [he_v936]; rfl) h_v935 h_a0 hinv273 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v936, s274, hinv274, h_v936⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping h_v935 he_v936 e_v936 v935
              store_step with ih.eo__24str_5fflatten s274 v936 _ hinv274 h64 (hG.rem hrem) h_v936 as ⟨v937, s275, hinv275, h_v937⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 h_v934 dropping h_v936 v936
              step as ⟨e_v938, he_v938⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s275 e_v938 (by rw [he_v938]; rfl) h_v934 h_v937 hinv275 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v938, s276, hinv276, h_v938⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v927 h_v933 dropping h_v934 h_v937 he_v938 e_v938 v934 v937
              store_step with ih.eo__24str_5fre_5fconsume_5frec s276 v927 v933 v938 _ _ _ hinv276 h64 (hG.rem hrem) h_v927 h_v933 h_v938 as ⟨v939, s277, hinv277, h_v939⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v927 h_v933 h_v938 v927 v933 v938
              store_step with ih.eo__24str_5fmembership_5fre s277 v939 _ hinv277 h64 (hG.rem hrem) h_v939 as ⟨v940, s278, hinv278, h_v940⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v939 v939
              step as ⟨e_v941, he_v941⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s278 e_v941 (by rw [he_v941]; exact empty_args) hinv278 h64 as ⟨v941, s279, hinv279, h_v941⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 dropping he_v941 e_v941
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s279 _ _ rfl hinv279 h64 as ⟨v942, s280, hinv280, h_v942⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 h_v941 dropping
              store_step with Store.apply_rep s280 v941 v942 _ _ hinv280 h64 h_v941 h_v942 (by ns_tac) (by ns_tac) as ⟨v943, s281, hinv281, h_v943⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 h_v940 dropping h_v941 h_v942 v941 v942
              step as ⟨e_v944, he_v944⟩
              store_step with Store.builtin_spec_eq s281 e_v944 (by rw [he_v944]; rfl) h_v940 h_v943 hinv281 h64 as ⟨v944, s282, hinv282, h_v944⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v940 h_v943 he_v944 e_v944 v940 v943
              step as ⟨e_v945, he_v945⟩
              store_step with Store.builtin_spec_not s282 e_v945 (by rw [he_v945]; rfl) h_v944 hinv282 h64 as ⟨v945, s283, hinv283, h_v945⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v922 dropping h_v944 he_v945 e_v945 v944
              step as ⟨e_v946, he_v946⟩
              store_step with Store.builtin_spec_and s283 e_v946 (by rw [he_v946]; rfl) h_v922 h_v945 hinv283 h64 as ⟨v946, s284, hinv284, h_v946⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v922 h_v945 he_v946 e_v946 v922 v945
              have h_ite_v971 := (show if_57_eo__24str_5fre_5fconsume s284 v946 v2 a0 ⦃ r s' => s'.Inv ∧ s284.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_57_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s284
                rcases Store.boolean_value_term h_v946 with ⟨hx_947, hbv_947⟩ | ⟨hx_947, hbv_947⟩ | ⟨hx_947, hbv_947⟩
                · ite_branch hbv_947
                  store_step with Store.literal_boolean_spec s284 true hinv284 h64 as ⟨v947, s285, hinv285, h_v947⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v946 v946
                  store_step with ih.eo__24re_5fflatten s285 v947 v2 _ _ hinv285 h64 (hG.rem hrem) h_v947 h_v2 as ⟨v948, s286, hinv286, h_v948⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v947 v947
                  step as ⟨e_v949, he_v949⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s286 e_v949 (by rw [he_v949]; exact empty_args) hinv286 h64 as ⟨v949, s287, hinv287, h_v949⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v948 dropping he_v949 e_v949
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s287 _ _ rfl hinv287 h64 as ⟨v950, s288, hinv288, h_v950⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v948 h_v949 dropping
                  store_step with Store.apply_rep s288 v949 v950 _ _ hinv288 h64 h_v949 h_v950 (by ns_tac) (by ns_tac) as ⟨v951, s289, hinv289, h_v951⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v948 dropping h_v949 h_v950 v949 v950
                  store_step with ih.eo__24re_5frev_5fmap_5frev s289 v948 v951 _ _ hinv289 h64 (hG.rem hrem) h_v948 h_v951 as ⟨v952, s290, hinv290, h_v952⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v948 h_v951 v948 v951
                  ite_done hinv290 hG with (eo_ite_true_rep _ hx_947 h_v952)
                · ite_branch hbv_947
                  step as ⟨e_v953, he_v953⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s284 e_v953 (by rw [he_v953]; exact empty_args) hinv284 h64 as ⟨v953, s285, hinv285, h_v953⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v946 he_v953 e_v953 v946
                  step as ⟨e_v954, he_v954⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s285 e_v954 (by rw [he_v954]; exact empty_args) hinv285 h64 as ⟨v954, s286, hinv286, h_v954⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v953 dropping he_v954 e_v954
                  step as ⟨e_v955, he_v955⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s286 e_v955 (by rw [he_v955]; rfl) h_v954 h_a0 hinv286 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v955, s287, hinv287, h_v955⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v953 dropping h_v954 he_v955 e_v955 v954
                  store_step with ih.eo__24str_5fflatten s287 v955 _ hinv287 h64 (hG.rem hrem) h_v955 as ⟨v956, s288, hinv288, h_v956⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v953 dropping h_v955 v955
                  step as ⟨e_v957, he_v957⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s288 e_v957 (by rw [he_v957]; rfl) h_v953 h_v956 hinv288 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v957, s289, hinv289, h_v957⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v953 h_v956 he_v957 e_v957 v953 v956
                  store_step with Store.literal_boolean_spec s289 true hinv289 h64 as ⟨v958, s290, hinv290, h_v958⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 dropping
                  store_step with ih.eo__24re_5fflatten s290 v958 v2 _ _ hinv290 h64 (hG.rem hrem) h_v958 h_v2 as ⟨v959, s291, hinv291, h_v959⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 dropping h_v958 v958
                  step as ⟨e_v960, he_v960⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s291 e_v960 (by rw [he_v960]; exact empty_args) hinv291 h64 as ⟨v960, s292, hinv292, h_v960⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v959 dropping he_v960 e_v960
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s292 _ _ rfl hinv292 h64 as ⟨v961, s293, hinv293, h_v961⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v959 h_v960 dropping
                  store_step with Store.apply_rep s293 v960 v961 _ _ hinv293 h64 h_v960 h_v961 (by ns_tac) (by ns_tac) as ⟨v962, s294, hinv294, h_v962⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v959 dropping h_v960 h_v961 v960 v961
                  store_step with ih.eo__24re_5frev_5fmap_5frev s294 v959 v962 _ _ hinv294 h64 (hG.rem hrem) h_v959 h_v962 as ⟨v963, s295, hinv295, h_v963⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 dropping h_v959 h_v962 v959 v962
                  step as ⟨e_v964, he_v964⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s295 e_v964 (by rw [he_v964]; exact empty_args) hinv295 h64 as ⟨v964, s296, hinv296, h_v964⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v963 dropping he_v964 e_v964
                  step as ⟨e_v965, he_v965⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s296 e_v965 (by rw [he_v965]; exact empty_args) hinv296 h64 as ⟨v965, s297, hinv297, h_v965⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v963 h_v964 dropping he_v965 e_v965
                  step as ⟨e_v966, he_v966⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s297 e_v966 (by rw [he_v966]; rfl) h_v965 h_a0 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v966, s298, hinv298, h_v966⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v963 h_v964 dropping h_v965 he_v966 e_v966 v965
                  store_step with ih.eo__24str_5fflatten s298 v966 _ hinv298 h64 (hG.rem hrem) h_v966 as ⟨v967, s299, hinv299, h_v967⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v963 h_v964 dropping h_v966 v966
                  step as ⟨e_v968, he_v968⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s299 e_v968 (by rw [he_v968]; rfl) h_v964 h_v967 hinv299 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v968, s300, hinv300, h_v968⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 h_v957 h_v963 dropping h_v964 h_v967 he_v968 e_v968 v964 v967
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s300 v957 v963 v968 _ _ _ hinv300 h64 (hG.rem hrem) h_v957 h_v963 h_v968 as ⟨v969, s301, hinv301, h_v969⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v957 h_v963 h_v968 v957 v963 v968
                  store_step with ih.eo__24str_5fmembership_5fre s301 v969 _ hinv301 h64 (hG.rem hrem) h_v969 as ⟨v970, s302, hinv302, h_v970⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_v969 v969
                  ite_done hinv302 hG with (eo_ite_false_rep _ hx_947 h_v970)
                · ite_branch hbv_947
                  ite_stuck hinv284 hG with hx_947)
              store_step with h_ite_v971 as ⟨v971, s285, hinv285, h_v971⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v921 dropping h_ite_v971 h_v946 v946
              store_step with ih.eo__24re_5fflatten s285 v921 v971 _ _ hinv285 h64 (hG.rem hrem) h_v921 h_v971 as ⟨v972, s286, hinv286, h_v972⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping h_v921 h_v971 v921 v971
              step as ⟨e_v973, he_v973⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s286 e_v973 (by rw [he_v973]; exact empty_args) hinv286 h64 as ⟨v973, s287, hinv287, h_v973⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 dropping he_v973 e_v973
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s287 _ _ rfl hinv287 h64 as ⟨v974, s288, hinv288, h_v974⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 h_v973 dropping
              store_step with Store.apply_rep s288 v973 v974 _ _ hinv288 h64 h_v973 h_v974 (by ns_tac) (by ns_tac) as ⟨v975, s289, hinv289, h_v975⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v972 dropping h_v973 h_v974 v973 v974
              store_step with ih.eo__24re_5frev_5fmap_5frev s289 v972 v975 _ _ hinv289 h64 (hG.rem hrem) h_v972 h_v975 as ⟨v976, s290, hinv290, h_v976⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 dropping h_v972 h_v975 v972 v975
              step as ⟨e_v977, he_v977⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s290 e_v977 (by rw [he_v977]; exact empty_args) hinv290 h64 as ⟨v977, s291, hinv291, h_v977⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 dropping he_v977 e_v977
              store_step with Store.literal_boolean_spec s291 true hinv291 h64 as ⟨v978, s292, hinv292, h_v978⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping
              step as ⟨e_v979, he_v979⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s292 e_v979 (by rw [he_v979]; exact empty_args) hinv292 h64 as ⟨v979, s293, hinv293, h_v979⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping he_v979 e_v979
              step as ⟨e_v980, he_v980⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s293 e_v980 (by rw [he_v980]; exact empty_args) hinv293 h64 as ⟨v980, s294, hinv294, h_v980⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping he_v980 e_v980
              step as ⟨e_v981, he_v981⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s294 e_v981 (by rw [he_v981]; rfl) h_v980 h_a0 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v981, s295, hinv295, h_v981⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping h_v980 he_v981 e_v981 v980
              store_step with ih.eo__24str_5fflatten s295 v981 _ hinv295 h64 (hG.rem hrem) h_v981 as ⟨v982, s296, hinv296, h_v982⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v979 dropping h_v981 v981
              step as ⟨e_v983, he_v983⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s296 e_v983 (by rw [he_v983]; rfl) h_v979 h_v982 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v983, s297, hinv297, h_v983⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v979 h_v982 he_v983 e_v983 v979 v982
              store_step with Store.literal_boolean_spec s297 true hinv297 h64 as ⟨v984, s298, hinv298, h_v984⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping
              store_step with ih.eo__24re_5fflatten s298 v984 v2 _ _ hinv298 h64 (hG.rem hrem) h_v984 h_v2 as ⟨v985, s299, hinv299, h_v985⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping h_v984 v984
              step as ⟨e_v986, he_v986⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s299 e_v986 (by rw [he_v986]; exact empty_args) hinv299 h64 as ⟨v986, s300, hinv300, h_v986⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 dropping he_v986 e_v986
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s300 _ _ rfl hinv300 h64 as ⟨v987, s301, hinv301, h_v987⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 h_v986 dropping
              store_step with Store.apply_rep s301 v986 v987 _ _ hinv301 h64 h_v986 h_v987 (by ns_tac) (by ns_tac) as ⟨v988, s302, hinv302, h_v988⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v985 dropping h_v986 h_v987 v986 v987
              store_step with ih.eo__24re_5frev_5fmap_5frev s302 v985 v988 _ _ hinv302 h64 (hG.rem hrem) h_v985 h_v988 as ⟨v989, s303, hinv303, h_v989⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 dropping h_v985 h_v988 v985 v988
              step as ⟨e_v990, he_v990⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s303 e_v990 (by rw [he_v990]; exact empty_args) hinv303 h64 as ⟨v990, s304, hinv304, h_v990⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 dropping he_v990 e_v990
              step as ⟨e_v991, he_v991⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s304 e_v991 (by rw [he_v991]; exact empty_args) hinv304 h64 as ⟨v991, s305, hinv305, h_v991⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping he_v991 e_v991
              step as ⟨e_v992, he_v992⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s305 e_v992 (by rw [he_v992]; rfl) h_v991 h_a0 hinv305 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v992, s306, hinv306, h_v992⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping h_v991 he_v992 e_v992 v991
              store_step with ih.eo__24str_5fflatten s306 v992 _ hinv306 h64 (hG.rem hrem) h_v992 as ⟨v993, s307, hinv307, h_v993⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 h_v990 dropping h_v992 v992
              step as ⟨e_v994, he_v994⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s307 e_v994 (by rw [he_v994]; rfl) h_v990 h_v993 hinv307 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v994, s308, hinv308, h_v994⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v983 h_v989 dropping h_v990 h_v993 he_v994 e_v994 v990 v993
              store_step with ih.eo__24str_5fre_5fconsume_5frec s308 v983 v989 v994 _ _ _ hinv308 h64 (hG.rem hrem) h_v983 h_v989 h_v994 as ⟨v995, s309, hinv309, h_v995⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v983 h_v989 h_v994 v983 v989 v994
              store_step with ih.eo__24str_5fmembership_5fre s309 v995 _ hinv309 h64 (hG.rem hrem) h_v995 as ⟨v996, s310, hinv310, h_v996⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v995 v995
              step as ⟨e_v997, he_v997⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s310 e_v997 (by rw [he_v997]; exact empty_args) hinv310 h64 as ⟨v997, s311, hinv311, h_v997⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 dropping he_v997 e_v997
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s311 _ _ rfl hinv311 h64 as ⟨v998, s312, hinv312, h_v998⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 h_v997 dropping
              store_step with Store.apply_rep s312 v997 v998 _ _ hinv312 h64 h_v997 h_v998 (by ns_tac) (by ns_tac) as ⟨v999, s313, hinv313, h_v999⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 h_v996 dropping h_v997 h_v998 v997 v998
              step as ⟨e_v1000, he_v1000⟩
              store_step with Store.builtin_spec_eq s313 e_v1000 (by rw [he_v1000]; rfl) h_v996 h_v999 hinv313 h64 as ⟨v1000, s314, hinv314, h_v1000⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v996 h_v999 he_v1000 e_v1000 v996 v999
              step as ⟨e_v1001, he_v1001⟩
              store_step with Store.builtin_spec_not s314 e_v1001 (by rw [he_v1001]; rfl) h_v1000 hinv314 h64 as ⟨v1001, s315, hinv315, h_v1001⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v978 dropping h_v1000 he_v1001 e_v1001 v1000
              step as ⟨e_v1002, he_v1002⟩
              store_step with Store.builtin_spec_and s315 e_v1002 (by rw [he_v1002]; rfl) h_v978 h_v1001 hinv315 h64 as ⟨v1002, s316, hinv316, h_v1002⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1001 h_v978 he_v1002 e_v1002 v1001 v978
              have h_ite_v1026 := (show if_59_eo__24str_5fre_5fconsume s316 v1002 a0 v2 ⦃ r s' => s'.Inv ∧ s316.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_59_eo__24str_5fre_5fconsume
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s316
                rcases Store.boolean_value_term h_v1002 with ⟨hx_1003, hbv_1003⟩ | ⟨hx_1003, hbv_1003⟩ | ⟨hx_1003, hbv_1003⟩
                · ite_branch hbv_1003
                  step as ⟨e_v1003, he_v1003⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s316 e_v1003 (by rw [he_v1003]; exact empty_args) hinv316 h64 as ⟨v1003, s317, hinv317, h_v1003⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1002 he_v1003 e_v1003 v1002
                  step as ⟨e_v1004, he_v1004⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s317 e_v1004 (by rw [he_v1004]; exact empty_args) hinv317 h64 as ⟨v1004, s318, hinv318, h_v1004⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1003 dropping he_v1004 e_v1004
                  step as ⟨e_v1005, he_v1005⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s318 e_v1005 (by rw [he_v1005]; rfl) h_v1004 h_a0 hinv318 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1005, s319, hinv319, h_v1005⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1003 dropping h_v1004 he_v1005 e_v1005 v1004
                  store_step with ih.eo__24str_5fflatten s319 v1005 _ hinv319 h64 (hG.rem hrem) h_v1005 as ⟨v1006, s320, hinv320, h_v1006⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1003 dropping h_v1005 v1005
                  step as ⟨e_v1007, he_v1007⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s320 e_v1007 (by rw [he_v1007]; rfl) h_v1003 h_v1006 hinv320 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1007, s321, hinv321, h_v1007⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1003 h_v1006 he_v1007 e_v1007 v1003 v1006
                  ite_done hinv321 hG with (eo_ite_true_rep _ hx_1003 h_v1007)
                · ite_branch hbv_1003
                  step as ⟨e_v1008, he_v1008⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s316 e_v1008 (by rw [he_v1008]; exact empty_args) hinv316 h64 as ⟨v1008, s317, hinv317, h_v1008⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1002 he_v1008 e_v1008 v1002
                  step as ⟨e_v1009, he_v1009⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s317 e_v1009 (by rw [he_v1009]; exact empty_args) hinv317 h64 as ⟨v1009, s318, hinv318, h_v1009⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1008 dropping he_v1009 e_v1009
                  step as ⟨e_v1010, he_v1010⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s318 e_v1010 (by rw [he_v1010]; rfl) h_v1009 h_a0 hinv318 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1010, s319, hinv319, h_v1010⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1008 dropping h_v1009 he_v1010 e_v1010 v1009
                  store_step with ih.eo__24str_5fflatten s319 v1010 _ hinv319 h64 (hG.rem hrem) h_v1010 as ⟨v1011, s320, hinv320, h_v1011⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1008 dropping h_v1010 v1010
                  step as ⟨e_v1012, he_v1012⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s320 e_v1012 (by rw [he_v1012]; rfl) h_v1008 h_v1011 hinv320 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1012, s321, hinv321, h_v1012⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1008 h_v1011 he_v1012 e_v1012 v1008 v1011
                  store_step with Store.literal_boolean_spec s321 true hinv321 h64 as ⟨v1013, s322, hinv322, h_v1013⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 dropping
                  store_step with ih.eo__24re_5fflatten s322 v1013 v2 _ _ hinv322 h64 (hG.rem hrem) h_v1013 h_v2 as ⟨v1014, s323, hinv323, h_v1014⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 dropping h_v1013 v1013
                  step as ⟨e_v1015, he_v1015⟩
                  store_step with CtorSpec.eo_str_2eto_5fre.construct s323 e_v1015 (by rw [he_v1015]; exact empty_args) hinv323 h64 as ⟨v1015, s324, hinv324, h_v1015⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1014 dropping he_v1015 e_v1015
                  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                  store_step with Store.literal_str_vec_spec s324 _ _ rfl hinv324 h64 as ⟨v1016, s325, hinv325, h_v1016⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1014 h_v1015 dropping
                  store_step with Store.apply_rep s325 v1015 v1016 _ _ hinv325 h64 h_v1015 h_v1016 (by ns_tac) (by ns_tac) as ⟨v1017, s326, hinv326, h_v1017⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1014 dropping h_v1015 h_v1016 v1015 v1016
                  store_step with ih.eo__24re_5frev_5fmap_5frev s326 v1014 v1017 _ _ hinv326 h64 (hG.rem hrem) h_v1014 h_v1017 as ⟨v1018, s327, hinv327, h_v1018⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 dropping h_v1014 h_v1017 v1014 v1017
                  step as ⟨e_v1019, he_v1019⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s327 e_v1019 (by rw [he_v1019]; exact empty_args) hinv327 h64 as ⟨v1019, s328, hinv328, h_v1019⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1018 dropping he_v1019 e_v1019
                  step as ⟨e_v1020, he_v1020⟩
                  store_step with CtorSpec.eo_str_2e_2b_2b.construct s328 e_v1020 (by rw [he_v1020]; exact empty_args) hinv328 h64 as ⟨v1020, s329, hinv329, h_v1020⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1018 h_v1019 dropping he_v1020 e_v1020
                  step as ⟨e_v1021, he_v1021⟩
                  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s329 e_v1021 (by rw [he_v1021]; rfl) h_v1020 h_a0 hinv329 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1021, s330, hinv330, h_v1021⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1018 h_v1019 dropping h_v1020 he_v1021 e_v1021 v1020
                  store_step with ih.eo__24str_5fflatten s330 v1021 _ hinv330 h64 (hG.rem hrem) h_v1021 as ⟨v1022, s331, hinv331, h_v1022⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1018 h_v1019 dropping h_v1021 v1021
                  step as ⟨e_v1023, he_v1023⟩
                  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s331 e_v1023 (by rw [he_v1023]; rfl) h_v1019 h_v1022 hinv331 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1023, s332, hinv332, h_v1023⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 h_v1012 h_v1018 dropping h_v1019 h_v1022 he_v1023 e_v1023 v1019 v1022
                  store_step with ih.eo__24str_5fre_5fconsume_5frec s332 v1012 v1018 v1023 _ _ _ hinv332 h64 (hG.rem hrem) h_v1012 h_v1018 h_v1023 as ⟨v1024, s333, hinv333, h_v1024⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1012 h_v1018 h_v1023 v1012 v1018 v1023
                  store_step with ih.eo__24str_5fmembership_5fstr s333 v1024 _ hinv333 h64 (hG.rem hrem) h_v1024 as ⟨v1025, s334, hinv334, h_v1025⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_v1024 v1024
                  ite_done hinv334 hG with (eo_ite_false_rep _ hx_1003 h_v1025)
                · ite_branch hbv_1003
                  ite_stuck hinv316 hG with hx_1003)
              store_step with h_ite_v1026 as ⟨v1026, s317, hinv317, h_v1026⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 h_v977 dropping h_ite_v1026 h_v1002 v1002
              step as ⟨e_v1027, he_v1027⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s317 e_v1027 (by rw [he_v1027]; rfl) h_v977 h_v1026 hinv317 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1027, s318, hinv318, h_v1027⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 h_v920 h_v976 dropping h_v1026 h_v977 he_v1027 e_v1027 v1026 v977
              store_step with ih.eo__24str_5fre_5fconsume_5frec s318 v920 v976 v1027 _ _ _ hinv318 h64 (hG.rem hrem) h_v920 h_v976 h_v1027 as ⟨v1028, s319, hinv319, h_v1028⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping h_v1027 h_v920 h_v976 v1027 v920 v976
              store_step with ih.eo__24str_5fmembership_5fre s319 v1028 _ hinv319 h64 (hG.rem hrem) h_v1028 as ⟨v1029, s320, hinv320, h_v1029⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 h_v869 dropping h_v1028 v1028
              store_step with ih.eo__24re_5funflatten s320 v869 v1029 _ _ hinv320 h64 (hG.rem hrem) h_v869 h_v1029 as ⟨v1030, s321, hinv321, h_v1030⟩ growing hG carrying h_a0 h_v2 h_v867 h_v868 dropping h_v1029 h_v869 v1029 v869
              step as ⟨e_v1031, he_v1031⟩
              store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s321 e_v1031 (by rw [he_v1031]; rfl) h_v868 h_v1030 hinv321 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v1031, s322, hinv322, h_v1031⟩ growing hG carrying h_a0 h_v2 h_v867 dropping h_v1030 h_v868 he_v1031 e_v1031 v1030 v868
              store_step with Store.apply_mk_rep s322 v867 v1031 _ _ hinv322 h64 h_v867 h_v1031 as ⟨v1032, s323, hinv323, h_v1032⟩ growing hG carrying h_a0 h_v2 dropping h_v1031 h_v867 v1031 v867
              ite_done hinv323 hG with (eo_ite_false_rep _ hx_702 h_v1032)
            · ite_branch hbv_702
              ite_stuck hinv133 hG with hx_702)
          store_step with h_ite_v1033 as ⟨v1033, s134, hinv134, h_v1033⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v1033 h_v701 v701
          ite_done hinv134 hG with (eo_ite_false_rep _ hx_540 h_v1033)
        · ite_branch hbv_540
          ite_stuck hinv42 hG with hx_540)
      store_step with h_ite_v1034 as ⟨v1034, s43, hinv43, h_v1034⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v1034 h_v539 hinv42 s42 v539
      store_step with ih.eo__24str_5fmembership_5fre s43 v1034 _ hinv43 h64 (hG.rem hrem) h_v1034 as ⟨v1035, s44, hinv44, h_v1035⟩ growing hG carrying h_a0 h_v2 dropping h_v1034 hinv43 s43 v1034
      step as ⟨e_v1036, he_v1036⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s44 e_v1036 (by rw [he_v1036]; exact empty_args) hinv44 h64 as ⟨v1036, s45, hinv45, h_v1036⟩ growing hG carrying h_a0 h_v2 h_v1035 dropping he_v1036 hinv44 e_v1036 s44
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s45 _ _ rfl hinv45 h64 as ⟨v1037, s46, hinv46, h_v1037⟩ growing hG carrying h_a0 h_v2 h_v1035 h_v1036 dropping hinv45 s45
      store_step with Store.apply_rep s46 v1036 v1037 _ _ hinv46 h64 h_v1036 h_v1037 (by ns_tac) (by ns_tac) as ⟨v1038, s47, hinv47, h_v1038⟩ growing hG carrying h_a0 h_v2 h_v1035 dropping h_v1036 h_v1037 hinv46 s46 v1036 v1037
      have h_req_v1559 := (show requires_128_eo__24str_5fre_5fconsume s47 v1035 v1038 a0 v2 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_128_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s47
        req_same v1035 v1038 with h_v1035 h_v1038 using hinv47 hG
        req_stuck h_v1035 as hq_v1035 using hinv47 hG
        step as ⟨e_v1039, he_v1039⟩
        store_step with CtorSpec.eo_str_2ein_5fre.construct s47 e_v1039 (by rw [he_v1039]; exact empty_args) hinv47 h64 as ⟨v1039, s48, hinv48, h_v1039⟩ growing hG carrying h_a0 h_v2 dropping h_v1035 h_v1038 he_v1039 hinv47 e_v1039 s47 v1035 v1038
        step as ⟨e_v1040, he_v1040⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s48 e_v1040 (by rw [he_v1040]; exact empty_args) hinv48 h64 as ⟨v1040, s49, hinv49, h_v1040⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping he_v1040 hinv48 e_v1040 s48
        step as ⟨e_v1041, he_v1041⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v1041 (by rw [he_v1041]; exact empty_args) hinv49 h64 as ⟨v1041, s50, hinv50, h_v1041⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping he_v1041 hinv49 e_v1041 s49
        step as ⟨e_v1042, he_v1042⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1042 (by rw [he_v1042]; rfl) h_v1041 h_a0 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1042, s51, hinv51, h_v1042⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping h_v1041 he_v1042 hinv50 e_v1042 s50 v1041
        store_step with ih.eo__24str_5fflatten s51 v1042 _ hinv51 h64 (hG.rem hrem) h_v1042 as ⟨v1043, s52, hinv52, h_v1043⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping h_v1042 hinv51 s51 v1042
        step as ⟨e_v1044, he_v1044⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1044 (by rw [he_v1044]; rfl) h_v1040 h_v1043 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1044, s53, hinv53, h_v1044⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1040 h_v1043 he_v1044 hinv52 e_v1044 s52 v1040 v1043
        store_step with Store.literal_boolean_spec s53 true hinv53 h64 as ⟨v1045, s54, hinv54, h_v1045⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping hinv53 s53
        store_step with ih.eo__24re_5fflatten s54 v1045 v2 _ _ hinv54 h64 (hG.rem hrem) h_v1045 h_v2 as ⟨v1046, s55, hinv55, h_v1046⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping h_v1045 hinv54 s54 v1045
        step as ⟨e_v1047, he_v1047⟩
        store_step with CtorSpec.eo_str_2eto_5fre.construct s55 e_v1047 (by rw [he_v1047]; exact empty_args) hinv55 h64 as ⟨v1047, s56, hinv56, h_v1047⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 dropping he_v1047 hinv55 e_v1047 s55
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s56 _ _ rfl hinv56 h64 as ⟨v1048, s57, hinv57, h_v1048⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 h_v1047 dropping hinv56 s56
        store_step with Store.apply_rep s57 v1047 v1048 _ _ hinv57 h64 h_v1047 h_v1048 (by ns_tac) (by ns_tac) as ⟨v1049, s58, hinv58, h_v1049⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 dropping h_v1047 h_v1048 hinv57 s57 v1047 v1048
        store_step with ih.eo__24re_5frev_5fmap_5frev s58 v1046 v1049 _ _ hinv58 h64 (hG.rem hrem) h_v1046 h_v1049 as ⟨v1050, s59, hinv59, h_v1050⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping h_v1046 h_v1049 hinv58 s58 v1046 v1049
        step as ⟨e_v1051, he_v1051⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s59 e_v1051 (by rw [he_v1051]; exact empty_args) hinv59 h64 as ⟨v1051, s60, hinv60, h_v1051⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 dropping he_v1051 hinv59 e_v1051 s59
        step as ⟨e_v1052, he_v1052⟩
        store_step with CtorSpec.eo_str_2e_2b_2b.construct s60 e_v1052 (by rw [he_v1052]; exact empty_args) hinv60 h64 as ⟨v1052, s61, hinv61, h_v1052⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping he_v1052 hinv60 e_v1052 s60
        step as ⟨e_v1053, he_v1053⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s61 e_v1053 (by rw [he_v1053]; rfl) h_v1052 h_a0 hinv61 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1053, s62, hinv62, h_v1053⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping h_v1052 he_v1053 hinv61 e_v1053 s61 v1052
        store_step with ih.eo__24str_5fflatten s62 v1053 _ hinv62 h64 (hG.rem hrem) h_v1053 as ⟨v1054, s63, hinv63, h_v1054⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping h_v1053 hinv62 s62 v1053
        step as ⟨e_v1055, he_v1055⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s63 e_v1055 (by rw [he_v1055]; rfl) h_v1051 h_v1054 hinv63 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1055, s64, hinv64, h_v1055⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 dropping h_v1051 h_v1054 he_v1055 hinv63 e_v1055 s63 v1051 v1054
        store_step with ih.eo__24str_5fre_5fconsume_5frec s64 v1044 v1050 v1055 _ _ _ hinv64 h64 (hG.rem hrem) h_v1044 h_v1050 h_v1055 as ⟨v1056, s65, hinv65, h_v1056⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1044 h_v1050 h_v1055 hinv64 s64 v1044 v1050 v1055
        store_step with Store.literal_boolean_spec s65 false hinv65 h64 as ⟨v1057, s66, hinv66, h_v1057⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1056 dropping hinv65 s65
        step as ⟨e_v1058, he_v1058⟩
        store_step with Store.builtin_spec_eq s66 e_v1058 (by rw [he_v1058]; rfl) h_v1056 h_v1057 hinv66 h64 as ⟨v1058, s67, hinv67, h_v1058⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1056 h_v1057 he_v1058 hinv66 e_v1058 s66 v1056 v1057
        have h_ite_v1553 := (show if_125_eo__24str_5fre_5fconsume s67 v1058 a0 v2 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
          unfold if_125_eo__24str_5fre_5fconsume
          have hrem := (hG.rem hrem)
          have hG := Store.Grows.refl s67
          rcases Store.boolean_value_term h_v1058 with ⟨hx_1059, hbv_1059⟩ | ⟨hx_1059, hbv_1059⟩ | ⟨hx_1059, hbv_1059⟩
          · ite_branch hbv_1059
            store_step with Store.literal_boolean_spec s67 false hinv67 h64 as ⟨v1059, s68, hinv68, h_v1059⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1058 v1058
            ite_done hinv68 hG with (eo_ite_true_rep _ hx_1059 h_v1059)
          · ite_branch hbv_1059
            step as ⟨e_v1060, he_v1060⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s67 e_v1060 (by rw [he_v1060]; exact empty_args) hinv67 h64 as ⟨v1060, s68, hinv68, h_v1060⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1058 he_v1060 e_v1060 v1058
            store_step with Store.literal_boolean_spec s68 true hinv68 h64 as ⟨v1061, s69, hinv69, h_v1061⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping
            step as ⟨e_v1062, he_v1062⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s69 e_v1062 (by rw [he_v1062]; exact empty_args) hinv69 h64 as ⟨v1062, s70, hinv70, h_v1062⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping he_v1062 e_v1062
            step as ⟨e_v1063, he_v1063⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s70 e_v1063 (by rw [he_v1063]; exact empty_args) hinv70 h64 as ⟨v1063, s71, hinv71, h_v1063⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1062 dropping he_v1063 e_v1063
            step as ⟨e_v1064, he_v1064⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1064 (by rw [he_v1064]; rfl) h_v1063 h_a0 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1064, s72, hinv72, h_v1064⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1062 dropping h_v1063 he_v1064 e_v1064 v1063
            store_step with ih.eo__24str_5fflatten s72 v1064 _ hinv72 h64 (hG.rem hrem) h_v1064 as ⟨v1065, s73, hinv73, h_v1065⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1062 dropping h_v1064 v1064
            step as ⟨e_v1066, he_v1066⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1066 (by rw [he_v1066]; rfl) h_v1062 h_v1065 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1066, s74, hinv74, h_v1066⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping h_v1062 h_v1065 he_v1066 e_v1066 v1062 v1065
            store_step with Store.literal_boolean_spec s74 true hinv74 h64 as ⟨v1067, s75, hinv75, h_v1067⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 dropping
            store_step with ih.eo__24re_5fflatten s75 v1067 v2 _ _ hinv75 h64 (hG.rem hrem) h_v1067 h_v2 as ⟨v1068, s76, hinv76, h_v1068⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 dropping h_v1067 hinv75 s75 v1067
            step as ⟨e_v1069, he_v1069⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s76 e_v1069 (by rw [he_v1069]; exact empty_args) hinv76 h64 as ⟨v1069, s77, hinv77, h_v1069⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1068 dropping he_v1069 hinv76 e_v1069 s76
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v1070, s78, hinv78, h_v1070⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1068 h_v1069 dropping hinv77 s77
            store_step with Store.apply_rep s78 v1069 v1070 _ _ hinv78 h64 h_v1069 h_v1070 (by ns_tac) (by ns_tac) as ⟨v1071, s79, hinv79, h_v1071⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1068 dropping h_v1069 h_v1070 hinv78 s78 v1069 v1070
            store_step with ih.eo__24re_5frev_5fmap_5frev s79 v1068 v1071 _ _ hinv79 h64 (hG.rem hrem) h_v1068 h_v1071 as ⟨v1072, s80, hinv80, h_v1072⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 dropping h_v1068 h_v1071 hinv79 s79 v1068 v1071
            step as ⟨e_v1073, he_v1073⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s80 e_v1073 (by rw [he_v1073]; exact empty_args) hinv80 h64 as ⟨v1073, s81, hinv81, h_v1073⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1072 dropping he_v1073 hinv80 e_v1073 s80
            step as ⟨e_v1074, he_v1074⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v1074 (by rw [he_v1074]; exact empty_args) hinv81 h64 as ⟨v1074, s82, hinv82, h_v1074⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping he_v1074 hinv81 e_v1074 s81
            step as ⟨e_v1075, he_v1075⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v1075 (by rw [he_v1075]; rfl) h_v1074 h_a0 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1075, s83, hinv83, h_v1075⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping h_v1074 he_v1075 hinv82 e_v1075 s82 v1074
            store_step with ih.eo__24str_5fflatten s83 v1075 _ hinv83 h64 (hG.rem hrem) h_v1075 as ⟨v1076, s84, hinv84, h_v1076⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping h_v1075 hinv83 s83 v1075
            step as ⟨e_v1077, he_v1077⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s84 e_v1077 (by rw [he_v1077]; rfl) h_v1073 h_v1076 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1077, s85, hinv85, h_v1077⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1066 h_v1072 dropping h_v1073 h_v1076 he_v1077 hinv84 e_v1077 s84 v1073 v1076
            store_step with ih.eo__24str_5fre_5fconsume_5frec s85 v1066 v1072 v1077 _ _ _ hinv85 h64 (hG.rem hrem) h_v1066 h_v1072 h_v1077 as ⟨v1078, s86, hinv86, h_v1078⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping h_v1066 h_v1072 h_v1077 hinv85 s85 v1066 v1072 v1077
            store_step with ih.eo__24str_5fmembership_5fre s86 v1078 _ hinv86 h64 (hG.rem hrem) h_v1078 as ⟨v1079, s87, hinv87, h_v1079⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping h_v1078 hinv86 s86 v1078
            step as ⟨e_v1080, he_v1080⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s87 e_v1080 (by rw [he_v1080]; exact empty_args) hinv87 h64 as ⟨v1080, s88, hinv88, h_v1080⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1079 dropping he_v1080 hinv87 e_v1080 s87
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s88 _ _ rfl hinv88 h64 as ⟨v1081, s89, hinv89, h_v1081⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1079 h_v1080 dropping hinv88 s88
            store_step with Store.apply_rep s89 v1080 v1081 _ _ hinv89 h64 h_v1080 h_v1081 (by ns_tac) (by ns_tac) as ⟨v1082, s90, hinv90, h_v1082⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 h_v1079 dropping h_v1080 h_v1081 hinv89 s89 v1080 v1081
            step as ⟨e_v1083, he_v1083⟩
            store_step with Store.builtin_spec_eq s90 e_v1083 (by rw [he_v1083]; rfl) h_v1079 h_v1082 hinv90 h64 as ⟨v1083, s91, hinv91, h_v1083⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping h_v1079 h_v1082 he_v1083 hinv90 e_v1083 s90 v1079 v1082
            step as ⟨e_v1084, he_v1084⟩
            store_step with Store.builtin_spec_not s91 e_v1084 (by rw [he_v1084]; rfl) h_v1083 hinv91 h64 as ⟨v1084, s92, hinv92, h_v1084⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1061 dropping h_v1083 he_v1084 hinv91 e_v1084 s91 v1083
            step as ⟨e_v1085, he_v1085⟩
            store_step with Store.builtin_spec_and s92 e_v1085 (by rw [he_v1085]; rfl) h_v1061 h_v1084 hinv92 h64 as ⟨v1085, s93, hinv93, h_v1085⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1061 h_v1084 he_v1085 hinv92 e_v1085 s92 v1061 v1084
            have h_ite_v1109 := (show if_85_eo__24str_5fre_5fconsume s93 v1085 a0 v2 ⦃ r s' => s'.Inv ∧ s93.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_85_eo__24str_5fre_5fconsume
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s93
              rcases Store.boolean_value_term h_v1085 with ⟨hx_1086, hbv_1086⟩ | ⟨hx_1086, hbv_1086⟩ | ⟨hx_1086, hbv_1086⟩
              · ite_branch hbv_1086
                step as ⟨e_v1086, he_v1086⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s93 e_v1086 (by rw [he_v1086]; exact empty_args) hinv93 h64 as ⟨v1086, s94, hinv94, h_v1086⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1085 he_v1086 e_v1086 v1085
                step as ⟨e_v1087, he_v1087⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s94 e_v1087 (by rw [he_v1087]; exact empty_args) hinv94 h64 as ⟨v1087, s95, hinv95, h_v1087⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1086 dropping he_v1087 e_v1087
                step as ⟨e_v1088, he_v1088⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v1088 (by rw [he_v1088]; rfl) h_v1087 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1088, s96, hinv96, h_v1088⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1086 dropping h_v1087 he_v1088 e_v1088 v1087
                store_step with ih.eo__24str_5fflatten s96 v1088 _ hinv96 h64 (hG.rem hrem) h_v1088 as ⟨v1089, s97, hinv97, h_v1089⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1086 dropping h_v1088 v1088
                step as ⟨e_v1090, he_v1090⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v1090 (by rw [he_v1090]; rfl) h_v1086 h_v1089 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1090, s98, hinv98, h_v1090⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1086 h_v1089 he_v1090 e_v1090 v1086 v1089
                ite_done hinv98 hG with (eo_ite_true_rep _ hx_1086 h_v1090)
              · ite_branch hbv_1086
                step as ⟨e_v1091, he_v1091⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s93 e_v1091 (by rw [he_v1091]; exact empty_args) hinv93 h64 as ⟨v1091, s94, hinv94, h_v1091⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1085 he_v1091 e_v1091 v1085
                step as ⟨e_v1092, he_v1092⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s94 e_v1092 (by rw [he_v1092]; exact empty_args) hinv94 h64 as ⟨v1092, s95, hinv95, h_v1092⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1091 dropping he_v1092 e_v1092
                step as ⟨e_v1093, he_v1093⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v1093 (by rw [he_v1093]; rfl) h_v1092 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1093, s96, hinv96, h_v1093⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1091 dropping h_v1092 he_v1093 e_v1093 v1092
                store_step with ih.eo__24str_5fflatten s96 v1093 _ hinv96 h64 (hG.rem hrem) h_v1093 as ⟨v1094, s97, hinv97, h_v1094⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1091 dropping h_v1093 v1093
                step as ⟨e_v1095, he_v1095⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v1095 (by rw [he_v1095]; rfl) h_v1091 h_v1094 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1095, s98, hinv98, h_v1095⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1091 h_v1094 he_v1095 e_v1095 v1091 v1094
                store_step with Store.literal_boolean_spec s98 true hinv98 h64 as ⟨v1096, s99, hinv99, h_v1096⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 dropping
                store_step with ih.eo__24re_5fflatten s99 v1096 v2 _ _ hinv99 h64 (hG.rem hrem) h_v1096 h_v2 as ⟨v1097, s100, hinv100, h_v1097⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 dropping h_v1096 v1096
                step as ⟨e_v1098, he_v1098⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s100 e_v1098 (by rw [he_v1098]; exact empty_args) hinv100 h64 as ⟨v1098, s101, hinv101, h_v1098⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1097 dropping he_v1098 e_v1098
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s101 _ _ rfl hinv101 h64 as ⟨v1099, s102, hinv102, h_v1099⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1097 h_v1098 dropping
                store_step with Store.apply_rep s102 v1098 v1099 _ _ hinv102 h64 h_v1098 h_v1099 (by ns_tac) (by ns_tac) as ⟨v1100, s103, hinv103, h_v1100⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1097 dropping h_v1098 h_v1099 v1098 v1099
                store_step with ih.eo__24re_5frev_5fmap_5frev s103 v1097 v1100 _ _ hinv103 h64 (hG.rem hrem) h_v1097 h_v1100 as ⟨v1101, s104, hinv104, h_v1101⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 dropping h_v1097 h_v1100 v1097 v1100
                step as ⟨e_v1102, he_v1102⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s104 e_v1102 (by rw [he_v1102]; exact empty_args) hinv104 h64 as ⟨v1102, s105, hinv105, h_v1102⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1101 dropping he_v1102 e_v1102
                step as ⟨e_v1103, he_v1103⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s105 e_v1103 (by rw [he_v1103]; exact empty_args) hinv105 h64 as ⟨v1103, s106, hinv106, h_v1103⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1101 h_v1102 dropping he_v1103 e_v1103
                step as ⟨e_v1104, he_v1104⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s106 e_v1104 (by rw [he_v1104]; rfl) h_v1103 h_a0 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1104, s107, hinv107, h_v1104⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1101 h_v1102 dropping h_v1103 he_v1104 e_v1104 v1103
                store_step with ih.eo__24str_5fflatten s107 v1104 _ hinv107 h64 (hG.rem hrem) h_v1104 as ⟨v1105, s108, hinv108, h_v1105⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1101 h_v1102 dropping h_v1104 v1104
                step as ⟨e_v1106, he_v1106⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s108 e_v1106 (by rw [he_v1106]; rfl) h_v1102 h_v1105 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1106, s109, hinv109, h_v1106⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 h_v1095 h_v1101 dropping h_v1102 h_v1105 he_v1106 e_v1106 v1102 v1105
                store_step with ih.eo__24str_5fre_5fconsume_5frec s109 v1095 v1101 v1106 _ _ _ hinv109 h64 (hG.rem hrem) h_v1095 h_v1101 h_v1106 as ⟨v1107, s110, hinv110, h_v1107⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1095 h_v1101 h_v1106 v1095 v1101 v1106
                store_step with ih.eo__24str_5fmembership_5fstr s110 v1107 _ hinv110 h64 (hG.rem hrem) h_v1107 as ⟨v1108, s111, hinv111, h_v1108⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_v1107 v1107
                ite_done hinv111 hG with (eo_ite_false_rep _ hx_1086 h_v1108)
              · ite_branch hbv_1086
                ite_stuck hinv93 hG with hx_1086)
            store_step with h_ite_v1109 as ⟨v1109, s94, hinv94, h_v1109⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1060 dropping h_ite_v1109 h_v1085 hinv93 s93 v1085
            step as ⟨e_v1110, he_v1110⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s94 e_v1110 (by rw [he_v1110]; rfl) h_v1060 h_v1109 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1110, s95, hinv95, h_v1110⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1060 h_v1109 he_v1110 hinv94 e_v1110 s94 v1060 v1109
            store_step with Store.literal_boolean_spec s95 true hinv95 h64 as ⟨v1111, s96, hinv96, h_v1111⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 dropping hinv95 s95
            store_step with Store.literal_boolean_spec s96 true hinv96 h64 as ⟨v1112, s97, hinv97, h_v1112⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping hinv96 s96
            step as ⟨e_v1113, he_v1113⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s97 e_v1113 (by rw [he_v1113]; exact empty_args) hinv97 h64 as ⟨v1113, s98, hinv98, h_v1113⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping he_v1113 hinv97 e_v1113 s97
            step as ⟨e_v1114, he_v1114⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s98 e_v1114 (by rw [he_v1114]; exact empty_args) hinv98 h64 as ⟨v1114, s99, hinv99, h_v1114⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1113 dropping he_v1114 hinv98 e_v1114 s98
            step as ⟨e_v1115, he_v1115⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s99 e_v1115 (by rw [he_v1115]; rfl) h_v1114 h_a0 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1115, s100, hinv100, h_v1115⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1113 dropping h_v1114 he_v1115 hinv99 e_v1115 s99 v1114
            store_step with ih.eo__24str_5fflatten s100 v1115 _ hinv100 h64 (hG.rem hrem) h_v1115 as ⟨v1116, s101, hinv101, h_v1116⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1113 dropping h_v1115 hinv100 s100 v1115
            step as ⟨e_v1117, he_v1117⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s101 e_v1117 (by rw [he_v1117]; rfl) h_v1113 h_v1116 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1117, s102, hinv102, h_v1117⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping h_v1113 h_v1116 he_v1117 hinv101 e_v1117 s101 v1113 v1116
            store_step with Store.literal_boolean_spec s102 true hinv102 h64 as ⟨v1118, s103, hinv103, h_v1118⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 dropping hinv102 s102
            store_step with ih.eo__24re_5fflatten s103 v1118 v2 _ _ hinv103 h64 (hG.rem hrem) h_v1118 h_v2 as ⟨v1119, s104, hinv104, h_v1119⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 dropping h_v1118 hinv103 s103 v1118
            step as ⟨e_v1120, he_v1120⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s104 e_v1120 (by rw [he_v1120]; exact empty_args) hinv104 h64 as ⟨v1120, s105, hinv105, h_v1120⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 dropping he_v1120 hinv104 e_v1120 s104
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s105 _ _ rfl hinv105 h64 as ⟨v1121, s106, hinv106, h_v1121⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 h_v1120 dropping hinv105 s105
            store_step with Store.apply_rep s106 v1120 v1121 _ _ hinv106 h64 h_v1120 h_v1121 (by ns_tac) (by ns_tac) as ⟨v1122, s107, hinv107, h_v1122⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 dropping h_v1120 h_v1121 hinv106 s106 v1120 v1121
            store_step with ih.eo__24re_5frev_5fmap_5frev s107 v1119 v1122 _ _ hinv107 h64 (hG.rem hrem) h_v1119 h_v1122 as ⟨v1123, s108, hinv108, h_v1123⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 dropping h_v1119 h_v1122 hinv107 s107 v1119 v1122
            step as ⟨e_v1124, he_v1124⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s108 e_v1124 (by rw [he_v1124]; exact empty_args) hinv108 h64 as ⟨v1124, s109, hinv109, h_v1124⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 dropping he_v1124 hinv108 e_v1124 s108
            step as ⟨e_v1125, he_v1125⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s109 e_v1125 (by rw [he_v1125]; exact empty_args) hinv109 h64 as ⟨v1125, s110, hinv110, h_v1125⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping he_v1125 hinv109 e_v1125 s109
            step as ⟨e_v1126, he_v1126⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s110 e_v1126 (by rw [he_v1126]; rfl) h_v1125 h_a0 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1126, s111, hinv111, h_v1126⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping h_v1125 he_v1126 hinv110 e_v1126 s110 v1125
            store_step with ih.eo__24str_5fflatten s111 v1126 _ hinv111 h64 (hG.rem hrem) h_v1126 as ⟨v1127, s112, hinv112, h_v1127⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping h_v1126 hinv111 s111 v1126
            step as ⟨e_v1128, he_v1128⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s112 e_v1128 (by rw [he_v1128]; rfl) h_v1124 h_v1127 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1128, s113, hinv113, h_v1128⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 dropping h_v1124 h_v1127 he_v1128 hinv112 e_v1128 s112 v1124 v1127
            store_step with ih.eo__24str_5fre_5fconsume_5frec s113 v1117 v1123 v1128 _ _ _ hinv113 h64 (hG.rem hrem) h_v1117 h_v1123 h_v1128 as ⟨v1129, s114, hinv114, h_v1129⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping h_v1117 h_v1123 h_v1128 hinv113 s113 v1117 v1123 v1128
            store_step with ih.eo__24str_5fmembership_5fre s114 v1129 _ hinv114 h64 (hG.rem hrem) h_v1129 as ⟨v1130, s115, hinv115, h_v1130⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping h_v1129 hinv114 s114 v1129
            step as ⟨e_v1131, he_v1131⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s115 e_v1131 (by rw [he_v1131]; exact empty_args) hinv115 h64 as ⟨v1131, s116, hinv116, h_v1131⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1130 dropping he_v1131 hinv115 e_v1131 s115
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s116 _ _ rfl hinv116 h64 as ⟨v1132, s117, hinv117, h_v1132⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1130 h_v1131 dropping hinv116 s116
            store_step with Store.apply_rep s117 v1131 v1132 _ _ hinv117 h64 h_v1131 h_v1132 (by ns_tac) (by ns_tac) as ⟨v1133, s118, hinv118, h_v1133⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 h_v1130 dropping h_v1131 h_v1132 hinv117 s117 v1131 v1132
            step as ⟨e_v1134, he_v1134⟩
            store_step with Store.builtin_spec_eq s118 e_v1134 (by rw [he_v1134]; rfl) h_v1130 h_v1133 hinv118 h64 as ⟨v1134, s119, hinv119, h_v1134⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping h_v1130 h_v1133 he_v1134 hinv118 e_v1134 s118 v1130 v1133
            step as ⟨e_v1135, he_v1135⟩
            store_step with Store.builtin_spec_not s119 e_v1135 (by rw [he_v1135]; rfl) h_v1134 hinv119 h64 as ⟨v1135, s120, hinv120, h_v1135⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1112 dropping h_v1134 he_v1135 hinv119 e_v1135 s119 v1134
            step as ⟨e_v1136, he_v1136⟩
            store_step with Store.builtin_spec_and s120 e_v1136 (by rw [he_v1136]; rfl) h_v1112 h_v1135 hinv120 h64 as ⟨v1136, s121, hinv121, h_v1136⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1112 h_v1135 he_v1136 hinv120 e_v1136 s120 v1112 v1135
            have h_ite_v1161 := (show if_87_eo__24str_5fre_5fconsume s121 v1136 v2 a0 ⦃ r s' => s'.Inv ∧ s121.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_87_eo__24str_5fre_5fconsume
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s121
              rcases Store.boolean_value_term h_v1136 with ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩ | ⟨hx_1137, hbv_1137⟩
              · ite_branch hbv_1137
                store_step with Store.literal_boolean_spec s121 true hinv121 h64 as ⟨v1137, s122, hinv122, h_v1137⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1136 v1136
                store_step with ih.eo__24re_5fflatten s122 v1137 v2 _ _ hinv122 h64 (hG.rem hrem) h_v1137 h_v2 as ⟨v1138, s123, hinv123, h_v1138⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1137 v1137
                step as ⟨e_v1139, he_v1139⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s123 e_v1139 (by rw [he_v1139]; exact empty_args) hinv123 h64 as ⟨v1139, s124, hinv124, h_v1139⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1138 dropping he_v1139 e_v1139
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s124 _ _ rfl hinv124 h64 as ⟨v1140, s125, hinv125, h_v1140⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1138 h_v1139 dropping
                store_step with Store.apply_rep s125 v1139 v1140 _ _ hinv125 h64 h_v1139 h_v1140 (by ns_tac) (by ns_tac) as ⟨v1141, s126, hinv126, h_v1141⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1138 dropping h_v1139 h_v1140 v1139 v1140
                store_step with ih.eo__24re_5frev_5fmap_5frev s126 v1138 v1141 _ _ hinv126 h64 (hG.rem hrem) h_v1138 h_v1141 as ⟨v1142, s127, hinv127, h_v1142⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1138 h_v1141 v1138 v1141
                ite_done hinv127 hG with (eo_ite_true_rep _ hx_1137 h_v1142)
              · ite_branch hbv_1137
                step as ⟨e_v1143, he_v1143⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s121 e_v1143 (by rw [he_v1143]; exact empty_args) hinv121 h64 as ⟨v1143, s122, hinv122, h_v1143⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1136 he_v1143 e_v1143 v1136
                step as ⟨e_v1144, he_v1144⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s122 e_v1144 (by rw [he_v1144]; exact empty_args) hinv122 h64 as ⟨v1144, s123, hinv123, h_v1144⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1143 dropping he_v1144 e_v1144
                step as ⟨e_v1145, he_v1145⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s123 e_v1145 (by rw [he_v1145]; rfl) h_v1144 h_a0 hinv123 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1145, s124, hinv124, h_v1145⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1143 dropping h_v1144 he_v1145 e_v1145 v1144
                store_step with ih.eo__24str_5fflatten s124 v1145 _ hinv124 h64 (hG.rem hrem) h_v1145 as ⟨v1146, s125, hinv125, h_v1146⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1143 dropping h_v1145 v1145
                step as ⟨e_v1147, he_v1147⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s125 e_v1147 (by rw [he_v1147]; rfl) h_v1143 h_v1146 hinv125 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1147, s126, hinv126, h_v1147⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1143 h_v1146 he_v1147 e_v1147 v1143 v1146
                store_step with Store.literal_boolean_spec s126 true hinv126 h64 as ⟨v1148, s127, hinv127, h_v1148⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 dropping
                store_step with ih.eo__24re_5fflatten s127 v1148 v2 _ _ hinv127 h64 (hG.rem hrem) h_v1148 h_v2 as ⟨v1149, s128, hinv128, h_v1149⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 dropping h_v1148 v1148
                step as ⟨e_v1150, he_v1150⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s128 e_v1150 (by rw [he_v1150]; exact empty_args) hinv128 h64 as ⟨v1150, s129, hinv129, h_v1150⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1149 dropping he_v1150 e_v1150
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s129 _ _ rfl hinv129 h64 as ⟨v1151, s130, hinv130, h_v1151⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1149 h_v1150 dropping
                store_step with Store.apply_rep s130 v1150 v1151 _ _ hinv130 h64 h_v1150 h_v1151 (by ns_tac) (by ns_tac) as ⟨v1152, s131, hinv131, h_v1152⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1149 dropping h_v1150 h_v1151 v1150 v1151
                store_step with ih.eo__24re_5frev_5fmap_5frev s131 v1149 v1152 _ _ hinv131 h64 (hG.rem hrem) h_v1149 h_v1152 as ⟨v1153, s132, hinv132, h_v1153⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 dropping h_v1149 h_v1152 v1149 v1152
                step as ⟨e_v1154, he_v1154⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s132 e_v1154 (by rw [he_v1154]; exact empty_args) hinv132 h64 as ⟨v1154, s133, hinv133, h_v1154⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1153 dropping he_v1154 e_v1154
                step as ⟨e_v1155, he_v1155⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s133 e_v1155 (by rw [he_v1155]; exact empty_args) hinv133 h64 as ⟨v1155, s134, hinv134, h_v1155⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1153 h_v1154 dropping he_v1155 e_v1155
                step as ⟨e_v1156, he_v1156⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s134 e_v1156 (by rw [he_v1156]; rfl) h_v1155 h_a0 hinv134 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1156, s135, hinv135, h_v1156⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1153 h_v1154 dropping h_v1155 he_v1156 e_v1156 v1155
                store_step with ih.eo__24str_5fflatten s135 v1156 _ hinv135 h64 (hG.rem hrem) h_v1156 as ⟨v1157, s136, hinv136, h_v1157⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1153 h_v1154 dropping h_v1156 v1156
                step as ⟨e_v1158, he_v1158⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s136 e_v1158 (by rw [he_v1158]; rfl) h_v1154 h_v1157 hinv136 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1158, s137, hinv137, h_v1158⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 h_v1147 h_v1153 dropping h_v1154 h_v1157 he_v1158 e_v1158 v1154 v1157
                store_step with ih.eo__24str_5fre_5fconsume_5frec s137 v1147 v1153 v1158 _ _ _ hinv137 h64 (hG.rem hrem) h_v1147 h_v1153 h_v1158 as ⟨v1159, s138, hinv138, h_v1159⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1147 h_v1153 h_v1158 v1147 v1153 v1158
                store_step with ih.eo__24str_5fmembership_5fre s138 v1159 _ hinv138 h64 (hG.rem hrem) h_v1159 as ⟨v1160, s139, hinv139, h_v1160⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_v1159 v1159
                ite_done hinv139 hG with (eo_ite_false_rep _ hx_1137 h_v1160)
              · ite_branch hbv_1137
                ite_stuck hinv121 hG with hx_1137)
            store_step with h_ite_v1161 as ⟨v1161, s122, hinv122, h_v1161⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1111 dropping h_ite_v1161 h_v1136 hinv121 s121 v1136
            store_step with ih.eo__24re_5fflatten s122 v1111 v1161 _ _ hinv122 h64 (hG.rem hrem) h_v1111 h_v1161 as ⟨v1162, s123, hinv123, h_v1162⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 dropping h_v1111 h_v1161 hinv122 s122 v1111 v1161
            step as ⟨e_v1163, he_v1163⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s123 e_v1163 (by rw [he_v1163]; exact empty_args) hinv123 h64 as ⟨v1163, s124, hinv124, h_v1163⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1162 dropping he_v1163 hinv123 e_v1163 s123
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s124 _ _ rfl hinv124 h64 as ⟨v1164, s125, hinv125, h_v1164⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1162 h_v1163 dropping hinv124 s124
            store_step with Store.apply_rep s125 v1163 v1164 _ _ hinv125 h64 h_v1163 h_v1164 (by ns_tac) (by ns_tac) as ⟨v1165, s126, hinv126, h_v1165⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1162 dropping h_v1163 h_v1164 hinv125 s125 v1163 v1164
            store_step with ih.eo__24re_5frev_5fmap_5frev s126 v1162 v1165 _ _ hinv126 h64 (hG.rem hrem) h_v1162 h_v1165 as ⟨v1166, s127, hinv127, h_v1166⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 dropping h_v1162 h_v1165 hinv126 s126 v1162 v1165
            step as ⟨e_v1167, he_v1167⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s127 e_v1167 (by rw [he_v1167]; exact empty_args) hinv127 h64 as ⟨v1167, s128, hinv128, h_v1167⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 dropping he_v1167 hinv127 e_v1167 s127
            store_step with Store.literal_boolean_spec s128 true hinv128 h64 as ⟨v1168, s129, hinv129, h_v1168⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping hinv128 s128
            step as ⟨e_v1169, he_v1169⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s129 e_v1169 (by rw [he_v1169]; exact empty_args) hinv129 h64 as ⟨v1169, s130, hinv130, h_v1169⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping he_v1169 hinv129 e_v1169 s129
            step as ⟨e_v1170, he_v1170⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s130 e_v1170 (by rw [he_v1170]; exact empty_args) hinv130 h64 as ⟨v1170, s131, hinv131, h_v1170⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping he_v1170 hinv130 e_v1170 s130
            step as ⟨e_v1171, he_v1171⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s131 e_v1171 (by rw [he_v1171]; rfl) h_v1170 h_a0 hinv131 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1171, s132, hinv132, h_v1171⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping h_v1170 he_v1171 hinv131 e_v1171 s131 v1170
            store_step with ih.eo__24str_5fflatten s132 v1171 _ hinv132 h64 (hG.rem hrem) h_v1171 as ⟨v1172, s133, hinv133, h_v1172⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping h_v1171 hinv132 s132 v1171
            step as ⟨e_v1173, he_v1173⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s133 e_v1173 (by rw [he_v1173]; rfl) h_v1169 h_v1172 hinv133 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1173, s134, hinv134, h_v1173⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1169 h_v1172 he_v1173 hinv133 e_v1173 s133 v1169 v1172
            store_step with Store.literal_boolean_spec s134 true hinv134 h64 as ⟨v1174, s135, hinv135, h_v1174⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping hinv134 s134
            store_step with ih.eo__24re_5fflatten s135 v1174 v2 _ _ hinv135 h64 (hG.rem hrem) h_v1174 h_v2 as ⟨v1175, s136, hinv136, h_v1175⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping h_v1174 hinv135 s135 v1174
            step as ⟨e_v1176, he_v1176⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s136 e_v1176 (by rw [he_v1176]; exact empty_args) hinv136 h64 as ⟨v1176, s137, hinv137, h_v1176⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 dropping he_v1176 hinv136 e_v1176 s136
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s137 _ _ rfl hinv137 h64 as ⟨v1177, s138, hinv138, h_v1177⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 h_v1176 dropping hinv137 s137
            store_step with Store.apply_rep s138 v1176 v1177 _ _ hinv138 h64 h_v1176 h_v1177 (by ns_tac) (by ns_tac) as ⟨v1178, s139, hinv139, h_v1178⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 dropping h_v1176 h_v1177 hinv138 s138 v1176 v1177
            store_step with ih.eo__24re_5frev_5fmap_5frev s139 v1175 v1178 _ _ hinv139 h64 (hG.rem hrem) h_v1175 h_v1178 as ⟨v1179, s140, hinv140, h_v1179⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping h_v1175 h_v1178 hinv139 s139 v1175 v1178
            step as ⟨e_v1180, he_v1180⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s140 e_v1180 (by rw [he_v1180]; exact empty_args) hinv140 h64 as ⟨v1180, s141, hinv141, h_v1180⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 dropping he_v1180 hinv140 e_v1180 s140
            step as ⟨e_v1181, he_v1181⟩
            store_step with CtorSpec.eo_str_2e_2b_2b.construct s141 e_v1181 (by rw [he_v1181]; exact empty_args) hinv141 h64 as ⟨v1181, s142, hinv142, h_v1181⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping he_v1181 hinv141 e_v1181 s141
            step as ⟨e_v1182, he_v1182⟩
            store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s142 e_v1182 (by rw [he_v1182]; rfl) h_v1181 h_a0 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1182, s143, hinv143, h_v1182⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping h_v1181 he_v1182 hinv142 e_v1182 s142 v1181
            store_step with ih.eo__24str_5fflatten s143 v1182 _ hinv143 h64 (hG.rem hrem) h_v1182 as ⟨v1183, s144, hinv144, h_v1183⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping h_v1182 hinv143 s143 v1182
            step as ⟨e_v1184, he_v1184⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s144 e_v1184 (by rw [he_v1184]; rfl) h_v1180 h_v1183 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1184, s145, hinv145, h_v1184⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 dropping h_v1180 h_v1183 he_v1184 hinv144 e_v1184 s144 v1180 v1183
            store_step with ih.eo__24str_5fre_5fconsume_5frec s145 v1173 v1179 v1184 _ _ _ hinv145 h64 (hG.rem hrem) h_v1173 h_v1179 h_v1184 as ⟨v1185, s146, hinv146, h_v1185⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1173 h_v1179 h_v1184 hinv145 s145 v1173 v1179 v1184
            store_step with ih.eo__24str_5fmembership_5fre s146 v1185 _ hinv146 h64 (hG.rem hrem) h_v1185 as ⟨v1186, s147, hinv147, h_v1186⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1185 hinv146 s146 v1185
            step as ⟨e_v1187, he_v1187⟩
            store_step with CtorSpec.eo_str_2eto_5fre.construct s147 e_v1187 (by rw [he_v1187]; exact empty_args) hinv147 h64 as ⟨v1187, s148, hinv148, h_v1187⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 dropping he_v1187 hinv147 e_v1187 s147
            try simp only [eostring.EoString.from_code_points, Std.bind_ok]
            store_step with Store.literal_str_vec_spec s148 _ _ rfl hinv148 h64 as ⟨v1188, s149, hinv149, h_v1188⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 h_v1187 dropping hinv148 s148
            store_step with Store.apply_rep s149 v1187 v1188 _ _ hinv149 h64 h_v1187 h_v1188 (by ns_tac) (by ns_tac) as ⟨v1189, s150, hinv150, h_v1189⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 dropping h_v1187 h_v1188 hinv149 s149 v1187 v1188
            step as ⟨e_v1190, he_v1190⟩
            store_step with Store.builtin_spec_eq s150 e_v1190 (by rw [he_v1190]; rfl) h_v1186 h_v1189 hinv150 h64 as ⟨v1190, s151, hinv151, h_v1190⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1186 h_v1189 he_v1190 hinv150 e_v1190 s150 v1186 v1189
            step as ⟨e_v1191, he_v1191⟩
            store_step with Store.builtin_spec_not s151 e_v1191 (by rw [he_v1191]; rfl) h_v1190 hinv151 h64 as ⟨v1191, s152, hinv152, h_v1191⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1190 he_v1191 hinv151 e_v1191 s151 v1190
            step as ⟨e_v1192, he_v1192⟩
            store_step with Store.builtin_spec_and s152 e_v1192 (by rw [he_v1192]; rfl) h_v1168 h_v1191 hinv152 h64 as ⟨v1192, s153, hinv153, h_v1192⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1168 h_v1191 he_v1192 hinv152 e_v1192 s152 v1168 v1191
            have h_ite_v1216 := (show if_89_eo__24str_5fre_5fconsume s153 v1192 a0 v2 ⦃ r s' => s'.Inv ∧ s153.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_89_eo__24str_5fre_5fconsume
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s153
              rcases Store.boolean_value_term h_v1192 with ⟨hx_1193, hbv_1193⟩ | ⟨hx_1193, hbv_1193⟩ | ⟨hx_1193, hbv_1193⟩
              · ite_branch hbv_1193
                step as ⟨e_v1193, he_v1193⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s153 e_v1193 (by rw [he_v1193]; exact empty_args) hinv153 h64 as ⟨v1193, s154, hinv154, h_v1193⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1192 he_v1193 e_v1193 v1192
                step as ⟨e_v1194, he_v1194⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s154 e_v1194 (by rw [he_v1194]; exact empty_args) hinv154 h64 as ⟨v1194, s155, hinv155, h_v1194⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1193 dropping he_v1194 e_v1194
                step as ⟨e_v1195, he_v1195⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v1195 (by rw [he_v1195]; rfl) h_v1194 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1195, s156, hinv156, h_v1195⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1193 dropping h_v1194 he_v1195 e_v1195 v1194
                store_step with ih.eo__24str_5fflatten s156 v1195 _ hinv156 h64 (hG.rem hrem) h_v1195 as ⟨v1196, s157, hinv157, h_v1196⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1193 dropping h_v1195 v1195
                step as ⟨e_v1197, he_v1197⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v1197 (by rw [he_v1197]; rfl) h_v1193 h_v1196 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1197, s158, hinv158, h_v1197⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1193 h_v1196 he_v1197 e_v1197 v1193 v1196
                ite_done hinv158 hG with (eo_ite_true_rep _ hx_1193 h_v1197)
              · ite_branch hbv_1193
                step as ⟨e_v1198, he_v1198⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s153 e_v1198 (by rw [he_v1198]; exact empty_args) hinv153 h64 as ⟨v1198, s154, hinv154, h_v1198⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1192 he_v1198 e_v1198 v1192
                step as ⟨e_v1199, he_v1199⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s154 e_v1199 (by rw [he_v1199]; exact empty_args) hinv154 h64 as ⟨v1199, s155, hinv155, h_v1199⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1198 dropping he_v1199 e_v1199
                step as ⟨e_v1200, he_v1200⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v1200 (by rw [he_v1200]; rfl) h_v1199 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1200, s156, hinv156, h_v1200⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1198 dropping h_v1199 he_v1200 e_v1200 v1199
                store_step with ih.eo__24str_5fflatten s156 v1200 _ hinv156 h64 (hG.rem hrem) h_v1200 as ⟨v1201, s157, hinv157, h_v1201⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1198 dropping h_v1200 v1200
                step as ⟨e_v1202, he_v1202⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v1202 (by rw [he_v1202]; rfl) h_v1198 h_v1201 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1202, s158, hinv158, h_v1202⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1198 h_v1201 he_v1202 e_v1202 v1198 v1201
                store_step with Store.literal_boolean_spec s158 true hinv158 h64 as ⟨v1203, s159, hinv159, h_v1203⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 dropping
                store_step with ih.eo__24re_5fflatten s159 v1203 v2 _ _ hinv159 h64 (hG.rem hrem) h_v1203 h_v2 as ⟨v1204, s160, hinv160, h_v1204⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 dropping h_v1203 v1203
                step as ⟨e_v1205, he_v1205⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s160 e_v1205 (by rw [he_v1205]; exact empty_args) hinv160 h64 as ⟨v1205, s161, hinv161, h_v1205⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 dropping he_v1205 e_v1205
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s161 _ _ rfl hinv161 h64 as ⟨v1206, s162, hinv162, h_v1206⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 h_v1205 dropping
                store_step with Store.apply_rep s162 v1205 v1206 _ _ hinv162 h64 h_v1205 h_v1206 (by ns_tac) (by ns_tac) as ⟨v1207, s163, hinv163, h_v1207⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 dropping h_v1205 h_v1206 v1205 v1206
                store_step with ih.eo__24re_5frev_5fmap_5frev s163 v1204 v1207 _ _ hinv163 h64 (hG.rem hrem) h_v1204 h_v1207 as ⟨v1208, s164, hinv164, h_v1208⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 dropping h_v1204 h_v1207 v1204 v1207
                step as ⟨e_v1209, he_v1209⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s164 e_v1209 (by rw [he_v1209]; exact empty_args) hinv164 h64 as ⟨v1209, s165, hinv165, h_v1209⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 dropping he_v1209 e_v1209
                step as ⟨e_v1210, he_v1210⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s165 e_v1210 (by rw [he_v1210]; exact empty_args) hinv165 h64 as ⟨v1210, s166, hinv166, h_v1210⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping he_v1210 e_v1210
                step as ⟨e_v1211, he_v1211⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s166 e_v1211 (by rw [he_v1211]; rfl) h_v1210 h_a0 hinv166 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1211, s167, hinv167, h_v1211⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping h_v1210 he_v1211 e_v1211 v1210
                store_step with ih.eo__24str_5fflatten s167 v1211 _ hinv167 h64 (hG.rem hrem) h_v1211 as ⟨v1212, s168, hinv168, h_v1212⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping h_v1211 v1211
                step as ⟨e_v1213, he_v1213⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s168 e_v1213 (by rw [he_v1213]; rfl) h_v1209 h_v1212 hinv168 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1213, s169, hinv169, h_v1213⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 dropping h_v1209 h_v1212 he_v1213 e_v1213 v1209 v1212
                store_step with ih.eo__24str_5fre_5fconsume_5frec s169 v1202 v1208 v1213 _ _ _ hinv169 h64 (hG.rem hrem) h_v1202 h_v1208 h_v1213 as ⟨v1214, s170, hinv170, h_v1214⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1202 h_v1208 h_v1213 v1202 v1208 v1213
                store_step with ih.eo__24str_5fmembership_5fstr s170 v1214 _ hinv170 h64 (hG.rem hrem) h_v1214 as ⟨v1215, s171, hinv171, h_v1215⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_v1214 v1214
                ite_done hinv171 hG with (eo_ite_false_rep _ hx_1193 h_v1215)
              · ite_branch hbv_1193
                ite_stuck hinv153 hG with hx_1193)
            store_step with h_ite_v1216 as ⟨v1216, s154, hinv154, h_v1216⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 h_v1167 dropping h_ite_v1216 h_v1192 hinv153 s153 v1192
            step as ⟨e_v1217, he_v1217⟩
            store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s154 e_v1217 (by rw [he_v1217]; rfl) h_v1167 h_v1216 hinv154 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1217, s155, hinv155, h_v1217⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1110 h_v1166 dropping h_v1167 h_v1216 he_v1217 hinv154 e_v1217 s154 v1167 v1216
            store_step with ih.eo__24str_5fre_5fconsume_5frec s155 v1110 v1166 v1217 _ _ _ hinv155 h64 (hG.rem hrem) h_v1110 h_v1166 h_v1217 as ⟨v1218, s156, hinv156, h_v1218⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1110 h_v1166 h_v1217 hinv155 s155 v1110 v1166 v1217
            store_step with Store.literal_boolean_spec s156 false hinv156 h64 as ⟨v1219, s157, hinv157, h_v1219⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1218 dropping hinv156 s156
            step as ⟨e_v1220, he_v1220⟩
            store_step with Store.builtin_spec_eq s157 e_v1220 (by rw [he_v1220]; rfl) h_v1218 h_v1219 hinv157 h64 as ⟨v1220, s158, hinv158, h_v1220⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1218 h_v1219 he_v1220 hinv157 e_v1220 s157 v1218 v1219
            have h_ite_v1552 := (show if_117_eo__24str_5fre_5fconsume s158 v1220 a0 v2 ⦃ r s' => s'.Inv ∧ s158.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
              unfold if_117_eo__24str_5fre_5fconsume
              have hrem := (hG.rem hrem)
              have hG := Store.Grows.refl s158
              rcases Store.boolean_value_term h_v1220 with ⟨hx_1221, hbv_1221⟩ | ⟨hx_1221, hbv_1221⟩ | ⟨hx_1221, hbv_1221⟩
              · ite_branch hbv_1221
                store_step with Store.literal_boolean_spec s158 false hinv158 h64 as ⟨v1221, s159, hinv159, h_v1221⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1220 v1220
                ite_done hinv159 hG with (eo_ite_true_rep _ hx_1221 h_v1221)
              · ite_branch hbv_1221
                step as ⟨e_v1222, he_v1222⟩
                store_step with CtorSpec.eo_str_2ein_5fre.construct s158 e_v1222 (by rw [he_v1222]; exact empty_args) hinv158 h64 as ⟨v1222, s159, hinv159, h_v1222⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1220 he_v1222 e_v1222 v1220
                step as ⟨e_v1223, he_v1223⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s159 e_v1223 (by rw [he_v1223]; exact empty_args) hinv159 h64 as ⟨v1223, s160, hinv160, h_v1223⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 dropping he_v1223 e_v1223
                step as ⟨e_v1224, he_v1224⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s160 e_v1224 (by rw [he_v1224]; exact empty_args) hinv160 h64 as ⟨v1224, s161, hinv161, h_v1224⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 dropping he_v1224 hinv160 e_v1224 s160
                store_step with Store.literal_boolean_spec s161 true hinv161 h64 as ⟨v1225, s162, hinv162, h_v1225⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping hinv161 s161
                step as ⟨e_v1226, he_v1226⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s162 e_v1226 (by rw [he_v1226]; exact empty_args) hinv162 h64 as ⟨v1226, s163, hinv163, h_v1226⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping he_v1226 hinv162 e_v1226 s162
                step as ⟨e_v1227, he_v1227⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s163 e_v1227 (by rw [he_v1227]; exact empty_args) hinv163 h64 as ⟨v1227, s164, hinv164, h_v1227⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping he_v1227 hinv163 e_v1227 s163
                step as ⟨e_v1228, he_v1228⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s164 e_v1228 (by rw [he_v1228]; rfl) h_v1227 h_a0 hinv164 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1228, s165, hinv165, h_v1228⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping h_v1227 he_v1228 hinv164 e_v1228 s164 v1227
                store_step with ih.eo__24str_5fflatten s165 v1228 _ hinv165 h64 (hG.rem hrem) h_v1228 as ⟨v1229, s166, hinv166, h_v1229⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping h_v1228 hinv165 s165 v1228
                step as ⟨e_v1230, he_v1230⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s166 e_v1230 (by rw [he_v1230]; rfl) h_v1226 h_v1229 hinv166 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1230, s167, hinv167, h_v1230⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1226 h_v1229 he_v1230 hinv166 e_v1230 s166 v1226 v1229
                store_step with Store.literal_boolean_spec s167 true hinv167 h64 as ⟨v1231, s168, hinv168, h_v1231⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping hinv167 s167
                store_step with ih.eo__24re_5fflatten s168 v1231 v2 _ _ hinv168 h64 (hG.rem hrem) h_v1231 h_v2 as ⟨v1232, s169, hinv169, h_v1232⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping h_v1231 hinv168 s168 v1231
                step as ⟨e_v1233, he_v1233⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s169 e_v1233 (by rw [he_v1233]; exact empty_args) hinv169 h64 as ⟨v1233, s170, hinv170, h_v1233⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 dropping he_v1233 hinv169 e_v1233 s169
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v1234, s171, hinv171, h_v1234⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 h_v1233 dropping hinv170 s170
                store_step with Store.apply_rep s171 v1233 v1234 _ _ hinv171 h64 h_v1233 h_v1234 (by ns_tac) (by ns_tac) as ⟨v1235, s172, hinv172, h_v1235⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 dropping h_v1233 h_v1234 hinv171 s171 v1233 v1234
                store_step with ih.eo__24re_5frev_5fmap_5frev s172 v1232 v1235 _ _ hinv172 h64 (hG.rem hrem) h_v1232 h_v1235 as ⟨v1236, s173, hinv173, h_v1236⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping h_v1232 h_v1235 hinv172 s172 v1232 v1235
                step as ⟨e_v1237, he_v1237⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s173 e_v1237 (by rw [he_v1237]; exact empty_args) hinv173 h64 as ⟨v1237, s174, hinv174, h_v1237⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 dropping he_v1237 hinv173 e_v1237 s173
                step as ⟨e_v1238, he_v1238⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s174 e_v1238 (by rw [he_v1238]; exact empty_args) hinv174 h64 as ⟨v1238, s175, hinv175, h_v1238⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping he_v1238 hinv174 e_v1238 s174
                step as ⟨e_v1239, he_v1239⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s175 e_v1239 (by rw [he_v1239]; rfl) h_v1238 h_a0 hinv175 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1239, s176, hinv176, h_v1239⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping h_v1238 he_v1239 hinv175 e_v1239 s175 v1238
                store_step with ih.eo__24str_5fflatten s176 v1239 _ hinv176 h64 (hG.rem hrem) h_v1239 as ⟨v1240, s177, hinv177, h_v1240⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping h_v1239 hinv176 s176 v1239
                step as ⟨e_v1241, he_v1241⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s177 e_v1241 (by rw [he_v1241]; rfl) h_v1237 h_v1240 hinv177 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1241, s178, hinv178, h_v1241⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 dropping h_v1237 h_v1240 he_v1241 hinv177 e_v1241 s177 v1237 v1240
                store_step with ih.eo__24str_5fre_5fconsume_5frec s178 v1230 v1236 v1241 _ _ _ hinv178 h64 (hG.rem hrem) h_v1230 h_v1236 h_v1241 as ⟨v1242, s179, hinv179, h_v1242⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1230 h_v1236 h_v1241 hinv178 s178 v1230 v1236 v1241
                store_step with ih.eo__24str_5fmembership_5fre s179 v1242 _ hinv179 h64 (hG.rem hrem) h_v1242 as ⟨v1243, s180, hinv180, h_v1243⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1242 hinv179 s179 v1242
                step as ⟨e_v1244, he_v1244⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s180 e_v1244 (by rw [he_v1244]; exact empty_args) hinv180 h64 as ⟨v1244, s181, hinv181, h_v1244⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 dropping he_v1244 hinv180 e_v1244 s180
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s181 _ _ rfl hinv181 h64 as ⟨v1245, s182, hinv182, h_v1245⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 h_v1244 dropping hinv181 s181
                store_step with Store.apply_rep s182 v1244 v1245 _ _ hinv182 h64 h_v1244 h_v1245 (by ns_tac) (by ns_tac) as ⟨v1246, s183, hinv183, h_v1246⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 dropping h_v1244 h_v1245 hinv182 s182 v1244 v1245
                step as ⟨e_v1247, he_v1247⟩
                store_step with Store.builtin_spec_eq s183 e_v1247 (by rw [he_v1247]; rfl) h_v1243 h_v1246 hinv183 h64 as ⟨v1247, s184, hinv184, h_v1247⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1243 h_v1246 he_v1247 hinv183 e_v1247 s183 v1243 v1246
                step as ⟨e_v1248, he_v1248⟩
                store_step with Store.builtin_spec_not s184 e_v1248 (by rw [he_v1248]; rfl) h_v1247 hinv184 h64 as ⟨v1248, s185, hinv185, h_v1248⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1247 he_v1248 hinv184 e_v1248 s184 v1247
                step as ⟨e_v1249, he_v1249⟩
                store_step with Store.builtin_spec_and s185 e_v1249 (by rw [he_v1249]; rfl) h_v1225 h_v1248 hinv185 h64 as ⟨v1249, s186, hinv186, h_v1249⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1225 h_v1248 he_v1249 hinv185 e_v1249 s185 v1225 v1248
                have h_ite_v1273 := (show if_91_eo__24str_5fre_5fconsume s186 v1249 a0 v2 ⦃ r s' => s'.Inv ∧ s186.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_91_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s186
                  rcases Store.boolean_value_term h_v1249 with ⟨hx_1250, hbv_1250⟩ | ⟨hx_1250, hbv_1250⟩ | ⟨hx_1250, hbv_1250⟩
                  · ite_branch hbv_1250
                    step as ⟨e_v1250, he_v1250⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s186 e_v1250 (by rw [he_v1250]; exact empty_args) hinv186 h64 as ⟨v1250, s187, hinv187, h_v1250⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1249 he_v1250 e_v1250 v1249
                    step as ⟨e_v1251, he_v1251⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s187 e_v1251 (by rw [he_v1251]; exact empty_args) hinv187 h64 as ⟨v1251, s188, hinv188, h_v1251⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1250 dropping he_v1251 e_v1251
                    step as ⟨e_v1252, he_v1252⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v1252 (by rw [he_v1252]; rfl) h_v1251 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1252, s189, hinv189, h_v1252⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1250 dropping h_v1251 he_v1252 e_v1252 v1251
                    store_step with ih.eo__24str_5fflatten s189 v1252 _ hinv189 h64 (hG.rem hrem) h_v1252 as ⟨v1253, s190, hinv190, h_v1253⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1250 dropping h_v1252 v1252
                    step as ⟨e_v1254, he_v1254⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v1254 (by rw [he_v1254]; rfl) h_v1250 h_v1253 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1254, s191, hinv191, h_v1254⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1250 h_v1253 he_v1254 e_v1254 v1250 v1253
                    ite_done hinv191 hG with (eo_ite_true_rep _ hx_1250 h_v1254)
                  · ite_branch hbv_1250
                    step as ⟨e_v1255, he_v1255⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s186 e_v1255 (by rw [he_v1255]; exact empty_args) hinv186 h64 as ⟨v1255, s187, hinv187, h_v1255⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1249 he_v1255 e_v1255 v1249
                    step as ⟨e_v1256, he_v1256⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s187 e_v1256 (by rw [he_v1256]; exact empty_args) hinv187 h64 as ⟨v1256, s188, hinv188, h_v1256⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1255 dropping he_v1256 e_v1256
                    step as ⟨e_v1257, he_v1257⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s188 e_v1257 (by rw [he_v1257]; rfl) h_v1256 h_a0 hinv188 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1257, s189, hinv189, h_v1257⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1255 dropping h_v1256 he_v1257 e_v1257 v1256
                    store_step with ih.eo__24str_5fflatten s189 v1257 _ hinv189 h64 (hG.rem hrem) h_v1257 as ⟨v1258, s190, hinv190, h_v1258⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1255 dropping h_v1257 v1257
                    step as ⟨e_v1259, he_v1259⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s190 e_v1259 (by rw [he_v1259]; rfl) h_v1255 h_v1258 hinv190 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1259, s191, hinv191, h_v1259⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1255 h_v1258 he_v1259 e_v1259 v1255 v1258
                    store_step with Store.literal_boolean_spec s191 true hinv191 h64 as ⟨v1260, s192, hinv192, h_v1260⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 dropping
                    store_step with ih.eo__24re_5fflatten s192 v1260 v2 _ _ hinv192 h64 (hG.rem hrem) h_v1260 h_v2 as ⟨v1261, s193, hinv193, h_v1261⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 dropping h_v1260 v1260
                    step as ⟨e_v1262, he_v1262⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s193 e_v1262 (by rw [he_v1262]; exact empty_args) hinv193 h64 as ⟨v1262, s194, hinv194, h_v1262⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1261 dropping he_v1262 e_v1262
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s194 _ _ rfl hinv194 h64 as ⟨v1263, s195, hinv195, h_v1263⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1261 h_v1262 dropping
                    store_step with Store.apply_rep s195 v1262 v1263 _ _ hinv195 h64 h_v1262 h_v1263 (by ns_tac) (by ns_tac) as ⟨v1264, s196, hinv196, h_v1264⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1261 dropping h_v1262 h_v1263 v1262 v1263
                    store_step with ih.eo__24re_5frev_5fmap_5frev s196 v1261 v1264 _ _ hinv196 h64 (hG.rem hrem) h_v1261 h_v1264 as ⟨v1265, s197, hinv197, h_v1265⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 dropping h_v1261 h_v1264 v1261 v1264
                    step as ⟨e_v1266, he_v1266⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s197 e_v1266 (by rw [he_v1266]; exact empty_args) hinv197 h64 as ⟨v1266, s198, hinv198, h_v1266⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1265 dropping he_v1266 e_v1266
                    step as ⟨e_v1267, he_v1267⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s198 e_v1267 (by rw [he_v1267]; exact empty_args) hinv198 h64 as ⟨v1267, s199, hinv199, h_v1267⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1265 h_v1266 dropping he_v1267 e_v1267
                    step as ⟨e_v1268, he_v1268⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s199 e_v1268 (by rw [he_v1268]; rfl) h_v1267 h_a0 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1268, s200, hinv200, h_v1268⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1265 h_v1266 dropping h_v1267 he_v1268 e_v1268 v1267
                    store_step with ih.eo__24str_5fflatten s200 v1268 _ hinv200 h64 (hG.rem hrem) h_v1268 as ⟨v1269, s201, hinv201, h_v1269⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1265 h_v1266 dropping h_v1268 v1268
                    step as ⟨e_v1270, he_v1270⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s201 e_v1270 (by rw [he_v1270]; rfl) h_v1266 h_v1269 hinv201 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1270, s202, hinv202, h_v1270⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 h_v1259 h_v1265 dropping h_v1266 h_v1269 he_v1270 e_v1270 v1266 v1269
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s202 v1259 v1265 v1270 _ _ _ hinv202 h64 (hG.rem hrem) h_v1259 h_v1265 h_v1270 as ⟨v1271, s203, hinv203, h_v1271⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1259 h_v1265 h_v1270 v1259 v1265 v1270
                    store_step with ih.eo__24str_5fmembership_5fstr s203 v1271 _ hinv203 h64 (hG.rem hrem) h_v1271 as ⟨v1272, s204, hinv204, h_v1272⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_v1271 v1271
                    ite_done hinv204 hG with (eo_ite_false_rep _ hx_1250 h_v1272)
                  · ite_branch hbv_1250
                    ite_stuck hinv186 hG with hx_1250)
                store_step with h_ite_v1273 as ⟨v1273, s187, hinv187, h_v1273⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1224 dropping h_ite_v1273 h_v1249 hinv186 s186 v1249
                step as ⟨e_v1274, he_v1274⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s187 e_v1274 (by rw [he_v1274]; rfl) h_v1224 h_v1273 hinv187 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1274, s188, hinv188, h_v1274⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 dropping h_v1224 h_v1273 he_v1274 hinv187 e_v1274 s187 v1224 v1273
                store_step with Store.literal_boolean_spec s188 true hinv188 h64 as ⟨v1275, s189, hinv189, h_v1275⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 dropping hinv188 s188
                store_step with Store.literal_boolean_spec s189 true hinv189 h64 as ⟨v1276, s190, hinv190, h_v1276⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping hinv189 s189
                step as ⟨e_v1277, he_v1277⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s190 e_v1277 (by rw [he_v1277]; exact empty_args) hinv190 h64 as ⟨v1277, s191, hinv191, h_v1277⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping he_v1277 hinv190 e_v1277 s190
                step as ⟨e_v1278, he_v1278⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s191 e_v1278 (by rw [he_v1278]; exact empty_args) hinv191 h64 as ⟨v1278, s192, hinv192, h_v1278⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping he_v1278 hinv191 e_v1278 s191
                step as ⟨e_v1279, he_v1279⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s192 e_v1279 (by rw [he_v1279]; rfl) h_v1278 h_a0 hinv192 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1279, s193, hinv193, h_v1279⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping h_v1278 he_v1279 hinv192 e_v1279 s192 v1278
                store_step with ih.eo__24str_5fflatten s193 v1279 _ hinv193 h64 (hG.rem hrem) h_v1279 as ⟨v1280, s194, hinv194, h_v1280⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping h_v1279 hinv193 s193 v1279
                step as ⟨e_v1281, he_v1281⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s194 e_v1281 (by rw [he_v1281]; rfl) h_v1277 h_v1280 hinv194 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1281, s195, hinv195, h_v1281⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1277 h_v1280 he_v1281 hinv194 e_v1281 s194 v1277 v1280
                store_step with Store.literal_boolean_spec s195 true hinv195 h64 as ⟨v1282, s196, hinv196, h_v1282⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping hinv195 s195
                store_step with ih.eo__24re_5fflatten s196 v1282 v2 _ _ hinv196 h64 (hG.rem hrem) h_v1282 h_v2 as ⟨v1283, s197, hinv197, h_v1283⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping h_v1282 hinv196 s196 v1282
                step as ⟨e_v1284, he_v1284⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s197 e_v1284 (by rw [he_v1284]; exact empty_args) hinv197 h64 as ⟨v1284, s198, hinv198, h_v1284⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 dropping he_v1284 hinv197 e_v1284 s197
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s198 _ _ rfl hinv198 h64 as ⟨v1285, s199, hinv199, h_v1285⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 h_v1284 dropping hinv198 s198
                store_step with Store.apply_rep s199 v1284 v1285 _ _ hinv199 h64 h_v1284 h_v1285 (by ns_tac) (by ns_tac) as ⟨v1286, s200, hinv200, h_v1286⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 dropping h_v1284 h_v1285 hinv199 s199 v1284 v1285
                store_step with ih.eo__24re_5frev_5fmap_5frev s200 v1283 v1286 _ _ hinv200 h64 (hG.rem hrem) h_v1283 h_v1286 as ⟨v1287, s201, hinv201, h_v1287⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping h_v1283 h_v1286 hinv200 s200 v1283 v1286
                step as ⟨e_v1288, he_v1288⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s201 e_v1288 (by rw [he_v1288]; exact empty_args) hinv201 h64 as ⟨v1288, s202, hinv202, h_v1288⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 dropping he_v1288 hinv201 e_v1288 s201
                step as ⟨e_v1289, he_v1289⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s202 e_v1289 (by rw [he_v1289]; exact empty_args) hinv202 h64 as ⟨v1289, s203, hinv203, h_v1289⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping he_v1289 hinv202 e_v1289 s202
                step as ⟨e_v1290, he_v1290⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s203 e_v1290 (by rw [he_v1290]; rfl) h_v1289 h_a0 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1290, s204, hinv204, h_v1290⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping h_v1289 he_v1290 hinv203 e_v1290 s203 v1289
                store_step with ih.eo__24str_5fflatten s204 v1290 _ hinv204 h64 (hG.rem hrem) h_v1290 as ⟨v1291, s205, hinv205, h_v1291⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping h_v1290 hinv204 s204 v1290
                step as ⟨e_v1292, he_v1292⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s205 e_v1292 (by rw [he_v1292]; rfl) h_v1288 h_v1291 hinv205 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1292, s206, hinv206, h_v1292⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 dropping h_v1288 h_v1291 he_v1292 hinv205 e_v1292 s205 v1288 v1291
                store_step with ih.eo__24str_5fre_5fconsume_5frec s206 v1281 v1287 v1292 _ _ _ hinv206 h64 (hG.rem hrem) h_v1281 h_v1287 h_v1292 as ⟨v1293, s207, hinv207, h_v1293⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1281 h_v1287 h_v1292 hinv206 s206 v1281 v1287 v1292
                store_step with ih.eo__24str_5fmembership_5fre s207 v1293 _ hinv207 h64 (hG.rem hrem) h_v1293 as ⟨v1294, s208, hinv208, h_v1294⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1293 hinv207 s207 v1293
                step as ⟨e_v1295, he_v1295⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s208 e_v1295 (by rw [he_v1295]; exact empty_args) hinv208 h64 as ⟨v1295, s209, hinv209, h_v1295⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 dropping he_v1295 hinv208 e_v1295 s208
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s209 _ _ rfl hinv209 h64 as ⟨v1296, s210, hinv210, h_v1296⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 h_v1295 dropping hinv209 s209
                store_step with Store.apply_rep s210 v1295 v1296 _ _ hinv210 h64 h_v1295 h_v1296 (by ns_tac) (by ns_tac) as ⟨v1297, s211, hinv211, h_v1297⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 dropping h_v1295 h_v1296 hinv210 s210 v1295 v1296
                step as ⟨e_v1298, he_v1298⟩
                store_step with Store.builtin_spec_eq s211 e_v1298 (by rw [he_v1298]; rfl) h_v1294 h_v1297 hinv211 h64 as ⟨v1298, s212, hinv212, h_v1298⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1294 h_v1297 he_v1298 hinv211 e_v1298 s211 v1294 v1297
                step as ⟨e_v1299, he_v1299⟩
                store_step with Store.builtin_spec_not s212 e_v1299 (by rw [he_v1299]; rfl) h_v1298 hinv212 h64 as ⟨v1299, s213, hinv213, h_v1299⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1298 he_v1299 hinv212 e_v1299 s212 v1298
                step as ⟨e_v1300, he_v1300⟩
                store_step with Store.builtin_spec_and s213 e_v1300 (by rw [he_v1300]; rfl) h_v1276 h_v1299 hinv213 h64 as ⟨v1300, s214, hinv214, h_v1300⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1276 h_v1299 he_v1300 hinv213 e_v1300 s213 v1276 v1299
                have h_ite_v1325 := (show if_93_eo__24str_5fre_5fconsume s214 v1300 v2 a0 ⦃ r s' => s'.Inv ∧ s214.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_93_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s214
                  rcases Store.boolean_value_term h_v1300 with ⟨hx_1301, hbv_1301⟩ | ⟨hx_1301, hbv_1301⟩ | ⟨hx_1301, hbv_1301⟩
                  · ite_branch hbv_1301
                    store_step with Store.literal_boolean_spec s214 true hinv214 h64 as ⟨v1301, s215, hinv215, h_v1301⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1300 v1300
                    store_step with ih.eo__24re_5fflatten s215 v1301 v2 _ _ hinv215 h64 (hG.rem hrem) h_v1301 h_v2 as ⟨v1302, s216, hinv216, h_v1302⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1301 v1301
                    step as ⟨e_v1303, he_v1303⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s216 e_v1303 (by rw [he_v1303]; exact empty_args) hinv216 h64 as ⟨v1303, s217, hinv217, h_v1303⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1302 dropping he_v1303 e_v1303
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v1304, s218, hinv218, h_v1304⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1302 h_v1303 dropping
                    store_step with Store.apply_rep s218 v1303 v1304 _ _ hinv218 h64 h_v1303 h_v1304 (by ns_tac) (by ns_tac) as ⟨v1305, s219, hinv219, h_v1305⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1302 dropping h_v1303 h_v1304 v1303 v1304
                    store_step with ih.eo__24re_5frev_5fmap_5frev s219 v1302 v1305 _ _ hinv219 h64 (hG.rem hrem) h_v1302 h_v1305 as ⟨v1306, s220, hinv220, h_v1306⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1302 h_v1305 v1302 v1305
                    ite_done hinv220 hG with (eo_ite_true_rep _ hx_1301 h_v1306)
                  · ite_branch hbv_1301
                    step as ⟨e_v1307, he_v1307⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s214 e_v1307 (by rw [he_v1307]; exact empty_args) hinv214 h64 as ⟨v1307, s215, hinv215, h_v1307⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1300 he_v1307 e_v1307 v1300
                    step as ⟨e_v1308, he_v1308⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s215 e_v1308 (by rw [he_v1308]; exact empty_args) hinv215 h64 as ⟨v1308, s216, hinv216, h_v1308⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1307 dropping he_v1308 e_v1308
                    step as ⟨e_v1309, he_v1309⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s216 e_v1309 (by rw [he_v1309]; rfl) h_v1308 h_a0 hinv216 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1309, s217, hinv217, h_v1309⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1307 dropping h_v1308 he_v1309 e_v1309 v1308
                    store_step with ih.eo__24str_5fflatten s217 v1309 _ hinv217 h64 (hG.rem hrem) h_v1309 as ⟨v1310, s218, hinv218, h_v1310⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1307 dropping h_v1309 v1309
                    step as ⟨e_v1311, he_v1311⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s218 e_v1311 (by rw [he_v1311]; rfl) h_v1307 h_v1310 hinv218 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1311, s219, hinv219, h_v1311⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1307 h_v1310 he_v1311 e_v1311 v1307 v1310
                    store_step with Store.literal_boolean_spec s219 true hinv219 h64 as ⟨v1312, s220, hinv220, h_v1312⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 dropping
                    store_step with ih.eo__24re_5fflatten s220 v1312 v2 _ _ hinv220 h64 (hG.rem hrem) h_v1312 h_v2 as ⟨v1313, s221, hinv221, h_v1313⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 dropping h_v1312 v1312
                    step as ⟨e_v1314, he_v1314⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s221 e_v1314 (by rw [he_v1314]; exact empty_args) hinv221 h64 as ⟨v1314, s222, hinv222, h_v1314⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1313 dropping he_v1314 e_v1314
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s222 _ _ rfl hinv222 h64 as ⟨v1315, s223, hinv223, h_v1315⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1313 h_v1314 dropping
                    store_step with Store.apply_rep s223 v1314 v1315 _ _ hinv223 h64 h_v1314 h_v1315 (by ns_tac) (by ns_tac) as ⟨v1316, s224, hinv224, h_v1316⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1313 dropping h_v1314 h_v1315 v1314 v1315
                    store_step with ih.eo__24re_5frev_5fmap_5frev s224 v1313 v1316 _ _ hinv224 h64 (hG.rem hrem) h_v1313 h_v1316 as ⟨v1317, s225, hinv225, h_v1317⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 dropping h_v1313 h_v1316 v1313 v1316
                    step as ⟨e_v1318, he_v1318⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s225 e_v1318 (by rw [he_v1318]; exact empty_args) hinv225 h64 as ⟨v1318, s226, hinv226, h_v1318⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1317 dropping he_v1318 e_v1318
                    step as ⟨e_v1319, he_v1319⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s226 e_v1319 (by rw [he_v1319]; exact empty_args) hinv226 h64 as ⟨v1319, s227, hinv227, h_v1319⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1317 h_v1318 dropping he_v1319 e_v1319
                    step as ⟨e_v1320, he_v1320⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s227 e_v1320 (by rw [he_v1320]; rfl) h_v1319 h_a0 hinv227 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1320, s228, hinv228, h_v1320⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1317 h_v1318 dropping h_v1319 he_v1320 e_v1320 v1319
                    store_step with ih.eo__24str_5fflatten s228 v1320 _ hinv228 h64 (hG.rem hrem) h_v1320 as ⟨v1321, s229, hinv229, h_v1321⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1317 h_v1318 dropping h_v1320 v1320
                    step as ⟨e_v1322, he_v1322⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s229 e_v1322 (by rw [he_v1322]; rfl) h_v1318 h_v1321 hinv229 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1322, s230, hinv230, h_v1322⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 h_v1311 h_v1317 dropping h_v1318 h_v1321 he_v1322 e_v1322 v1318 v1321
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s230 v1311 v1317 v1322 _ _ _ hinv230 h64 (hG.rem hrem) h_v1311 h_v1317 h_v1322 as ⟨v1323, s231, hinv231, h_v1323⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1311 h_v1317 h_v1322 v1311 v1317 v1322
                    store_step with ih.eo__24str_5fmembership_5fre s231 v1323 _ hinv231 h64 (hG.rem hrem) h_v1323 as ⟨v1324, s232, hinv232, h_v1324⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1323 v1323
                    ite_done hinv232 hG with (eo_ite_false_rep _ hx_1301 h_v1324)
                  · ite_branch hbv_1301
                    ite_stuck hinv214 hG with hx_1301)
                store_step with h_ite_v1325 as ⟨v1325, s215, hinv215, h_v1325⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_ite_v1325 h_v1300 hinv214 s214 v1300
                store_step with ih.eo__24re_5fflatten s215 v1275 v1325 _ _ hinv215 h64 (hG.rem hrem) h_v1275 h_v1325 as ⟨v1326, s216, hinv216, h_v1326⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 dropping h_v1275 h_v1325 hinv215 s215 v1275 v1325
                step as ⟨e_v1327, he_v1327⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s216 e_v1327 (by rw [he_v1327]; exact empty_args) hinv216 h64 as ⟨v1327, s217, hinv217, h_v1327⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1326 dropping he_v1327 hinv216 e_v1327 s216
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v1328, s218, hinv218, h_v1328⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1326 h_v1327 dropping hinv217 s217
                store_step with Store.apply_rep s218 v1327 v1328 _ _ hinv218 h64 h_v1327 h_v1328 (by ns_tac) (by ns_tac) as ⟨v1329, s219, hinv219, h_v1329⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1326 dropping h_v1327 h_v1328 hinv218 s218 v1327 v1328
                store_step with ih.eo__24re_5frev_5fmap_5frev s219 v1326 v1329 _ _ hinv219 h64 (hG.rem hrem) h_v1326 h_v1329 as ⟨v1330, s220, hinv220, h_v1330⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 dropping h_v1326 h_v1329 hinv219 s219 v1326 v1329
                step as ⟨e_v1331, he_v1331⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s220 e_v1331 (by rw [he_v1331]; exact empty_args) hinv220 h64 as ⟨v1331, s221, hinv221, h_v1331⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 dropping he_v1331 hinv220 e_v1331 s220
                store_step with Store.literal_boolean_spec s221 true hinv221 h64 as ⟨v1332, s222, hinv222, h_v1332⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping hinv221 s221
                step as ⟨e_v1333, he_v1333⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s222 e_v1333 (by rw [he_v1333]; exact empty_args) hinv222 h64 as ⟨v1333, s223, hinv223, h_v1333⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping he_v1333 hinv222 e_v1333 s222
                step as ⟨e_v1334, he_v1334⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s223 e_v1334 (by rw [he_v1334]; exact empty_args) hinv223 h64 as ⟨v1334, s224, hinv224, h_v1334⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping he_v1334 hinv223 e_v1334 s223
                step as ⟨e_v1335, he_v1335⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s224 e_v1335 (by rw [he_v1335]; rfl) h_v1334 h_a0 hinv224 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1335, s225, hinv225, h_v1335⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping h_v1334 he_v1335 hinv224 e_v1335 s224 v1334
                store_step with ih.eo__24str_5fflatten s225 v1335 _ hinv225 h64 (hG.rem hrem) h_v1335 as ⟨v1336, s226, hinv226, h_v1336⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping h_v1335 hinv225 s225 v1335
                step as ⟨e_v1337, he_v1337⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s226 e_v1337 (by rw [he_v1337]; rfl) h_v1333 h_v1336 hinv226 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1337, s227, hinv227, h_v1337⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1333 h_v1336 he_v1337 hinv226 e_v1337 s226 v1333 v1336
                store_step with Store.literal_boolean_spec s227 true hinv227 h64 as ⟨v1338, s228, hinv228, h_v1338⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping hinv227 s227
                store_step with ih.eo__24re_5fflatten s228 v1338 v2 _ _ hinv228 h64 (hG.rem hrem) h_v1338 h_v2 as ⟨v1339, s229, hinv229, h_v1339⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping h_v1338 hinv228 s228 v1338
                step as ⟨e_v1340, he_v1340⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s229 e_v1340 (by rw [he_v1340]; exact empty_args) hinv229 h64 as ⟨v1340, s230, hinv230, h_v1340⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 dropping he_v1340 hinv229 e_v1340 s229
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s230 _ _ rfl hinv230 h64 as ⟨v1341, s231, hinv231, h_v1341⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 h_v1340 dropping hinv230 s230
                store_step with Store.apply_rep s231 v1340 v1341 _ _ hinv231 h64 h_v1340 h_v1341 (by ns_tac) (by ns_tac) as ⟨v1342, s232, hinv232, h_v1342⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 dropping h_v1340 h_v1341 hinv231 s231 v1340 v1341
                store_step with ih.eo__24re_5frev_5fmap_5frev s232 v1339 v1342 _ _ hinv232 h64 (hG.rem hrem) h_v1339 h_v1342 as ⟨v1343, s233, hinv233, h_v1343⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping h_v1339 h_v1342 hinv232 s232 v1339 v1342
                step as ⟨e_v1344, he_v1344⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s233 e_v1344 (by rw [he_v1344]; exact empty_args) hinv233 h64 as ⟨v1344, s234, hinv234, h_v1344⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 dropping he_v1344 hinv233 e_v1344 s233
                step as ⟨e_v1345, he_v1345⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s234 e_v1345 (by rw [he_v1345]; exact empty_args) hinv234 h64 as ⟨v1345, s235, hinv235, h_v1345⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping he_v1345 hinv234 e_v1345 s234
                step as ⟨e_v1346, he_v1346⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v1346 (by rw [he_v1346]; rfl) h_v1345 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1346, s236, hinv236, h_v1346⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping h_v1345 he_v1346 hinv235 e_v1346 s235 v1345
                store_step with ih.eo__24str_5fflatten s236 v1346 _ hinv236 h64 (hG.rem hrem) h_v1346 as ⟨v1347, s237, hinv237, h_v1347⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping h_v1346 hinv236 s236 v1346
                step as ⟨e_v1348, he_v1348⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v1348 (by rw [he_v1348]; rfl) h_v1344 h_v1347 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1348, s238, hinv238, h_v1348⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 dropping h_v1344 h_v1347 he_v1348 hinv237 e_v1348 s237 v1344 v1347
                store_step with ih.eo__24str_5fre_5fconsume_5frec s238 v1337 v1343 v1348 _ _ _ hinv238 h64 (hG.rem hrem) h_v1337 h_v1343 h_v1348 as ⟨v1349, s239, hinv239, h_v1349⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1337 h_v1343 h_v1348 hinv238 s238 v1337 v1343 v1348
                store_step with ih.eo__24str_5fmembership_5fre s239 v1349 _ hinv239 h64 (hG.rem hrem) h_v1349 as ⟨v1350, s240, hinv240, h_v1350⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1349 hinv239 s239 v1349
                step as ⟨e_v1351, he_v1351⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s240 e_v1351 (by rw [he_v1351]; exact empty_args) hinv240 h64 as ⟨v1351, s241, hinv241, h_v1351⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 dropping he_v1351 hinv240 e_v1351 s240
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s241 _ _ rfl hinv241 h64 as ⟨v1352, s242, hinv242, h_v1352⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 h_v1351 dropping hinv241 s241
                store_step with Store.apply_rep s242 v1351 v1352 _ _ hinv242 h64 h_v1351 h_v1352 (by ns_tac) (by ns_tac) as ⟨v1353, s243, hinv243, h_v1353⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 dropping h_v1351 h_v1352 hinv242 s242 v1351 v1352
                step as ⟨e_v1354, he_v1354⟩
                store_step with Store.builtin_spec_eq s243 e_v1354 (by rw [he_v1354]; rfl) h_v1350 h_v1353 hinv243 h64 as ⟨v1354, s244, hinv244, h_v1354⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1350 h_v1353 he_v1354 hinv243 e_v1354 s243 v1350 v1353
                step as ⟨e_v1355, he_v1355⟩
                store_step with Store.builtin_spec_not s244 e_v1355 (by rw [he_v1355]; rfl) h_v1354 hinv244 h64 as ⟨v1355, s245, hinv245, h_v1355⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1354 he_v1355 hinv244 e_v1355 s244 v1354
                step as ⟨e_v1356, he_v1356⟩
                store_step with Store.builtin_spec_and s245 e_v1356 (by rw [he_v1356]; rfl) h_v1332 h_v1355 hinv245 h64 as ⟨v1356, s246, hinv246, h_v1356⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1332 h_v1355 he_v1356 hinv245 e_v1356 s245 v1332 v1355
                have h_ite_v1380 := (show if_95_eo__24str_5fre_5fconsume s246 v1356 a0 v2 ⦃ r s' => s'.Inv ∧ s246.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_95_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s246
                  rcases Store.boolean_value_term h_v1356 with ⟨hx_1357, hbv_1357⟩ | ⟨hx_1357, hbv_1357⟩ | ⟨hx_1357, hbv_1357⟩
                  · ite_branch hbv_1357
                    step as ⟨e_v1357, he_v1357⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s246 e_v1357 (by rw [he_v1357]; exact empty_args) hinv246 h64 as ⟨v1357, s247, hinv247, h_v1357⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1356 he_v1357 e_v1357 v1356
                    step as ⟨e_v1358, he_v1358⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s247 e_v1358 (by rw [he_v1358]; exact empty_args) hinv247 h64 as ⟨v1358, s248, hinv248, h_v1358⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1357 dropping he_v1358 e_v1358
                    step as ⟨e_v1359, he_v1359⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s248 e_v1359 (by rw [he_v1359]; rfl) h_v1358 h_a0 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1359, s249, hinv249, h_v1359⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1357 dropping h_v1358 he_v1359 e_v1359 v1358
                    store_step with ih.eo__24str_5fflatten s249 v1359 _ hinv249 h64 (hG.rem hrem) h_v1359 as ⟨v1360, s250, hinv250, h_v1360⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1357 dropping h_v1359 v1359
                    step as ⟨e_v1361, he_v1361⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s250 e_v1361 (by rw [he_v1361]; rfl) h_v1357 h_v1360 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1361, s251, hinv251, h_v1361⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1357 h_v1360 he_v1361 e_v1361 v1357 v1360
                    ite_done hinv251 hG with (eo_ite_true_rep _ hx_1357 h_v1361)
                  · ite_branch hbv_1357
                    step as ⟨e_v1362, he_v1362⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s246 e_v1362 (by rw [he_v1362]; exact empty_args) hinv246 h64 as ⟨v1362, s247, hinv247, h_v1362⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1356 he_v1362 e_v1362 v1356
                    step as ⟨e_v1363, he_v1363⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s247 e_v1363 (by rw [he_v1363]; exact empty_args) hinv247 h64 as ⟨v1363, s248, hinv248, h_v1363⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1362 dropping he_v1363 e_v1363
                    step as ⟨e_v1364, he_v1364⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s248 e_v1364 (by rw [he_v1364]; rfl) h_v1363 h_a0 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1364, s249, hinv249, h_v1364⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1362 dropping h_v1363 he_v1364 e_v1364 v1363
                    store_step with ih.eo__24str_5fflatten s249 v1364 _ hinv249 h64 (hG.rem hrem) h_v1364 as ⟨v1365, s250, hinv250, h_v1365⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1362 dropping h_v1364 v1364
                    step as ⟨e_v1366, he_v1366⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s250 e_v1366 (by rw [he_v1366]; rfl) h_v1362 h_v1365 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1366, s251, hinv251, h_v1366⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1362 h_v1365 he_v1366 e_v1366 v1362 v1365
                    store_step with Store.literal_boolean_spec s251 true hinv251 h64 as ⟨v1367, s252, hinv252, h_v1367⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 dropping
                    store_step with ih.eo__24re_5fflatten s252 v1367 v2 _ _ hinv252 h64 (hG.rem hrem) h_v1367 h_v2 as ⟨v1368, s253, hinv253, h_v1368⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 dropping h_v1367 v1367
                    step as ⟨e_v1369, he_v1369⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s253 e_v1369 (by rw [he_v1369]; exact empty_args) hinv253 h64 as ⟨v1369, s254, hinv254, h_v1369⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1368 dropping he_v1369 e_v1369
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s254 _ _ rfl hinv254 h64 as ⟨v1370, s255, hinv255, h_v1370⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1368 h_v1369 dropping
                    store_step with Store.apply_rep s255 v1369 v1370 _ _ hinv255 h64 h_v1369 h_v1370 (by ns_tac) (by ns_tac) as ⟨v1371, s256, hinv256, h_v1371⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1368 dropping h_v1369 h_v1370 v1369 v1370
                    store_step with ih.eo__24re_5frev_5fmap_5frev s256 v1368 v1371 _ _ hinv256 h64 (hG.rem hrem) h_v1368 h_v1371 as ⟨v1372, s257, hinv257, h_v1372⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 dropping h_v1368 h_v1371 v1368 v1371
                    step as ⟨e_v1373, he_v1373⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s257 e_v1373 (by rw [he_v1373]; exact empty_args) hinv257 h64 as ⟨v1373, s258, hinv258, h_v1373⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1372 dropping he_v1373 e_v1373
                    step as ⟨e_v1374, he_v1374⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s258 e_v1374 (by rw [he_v1374]; exact empty_args) hinv258 h64 as ⟨v1374, s259, hinv259, h_v1374⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1372 h_v1373 dropping he_v1374 e_v1374
                    step as ⟨e_v1375, he_v1375⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s259 e_v1375 (by rw [he_v1375]; rfl) h_v1374 h_a0 hinv259 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1375, s260, hinv260, h_v1375⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1372 h_v1373 dropping h_v1374 he_v1375 e_v1375 v1374
                    store_step with ih.eo__24str_5fflatten s260 v1375 _ hinv260 h64 (hG.rem hrem) h_v1375 as ⟨v1376, s261, hinv261, h_v1376⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1372 h_v1373 dropping h_v1375 v1375
                    step as ⟨e_v1377, he_v1377⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s261 e_v1377 (by rw [he_v1377]; rfl) h_v1373 h_v1376 hinv261 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1377, s262, hinv262, h_v1377⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1366 h_v1372 dropping h_v1373 h_v1376 he_v1377 e_v1377 v1373 v1376
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s262 v1366 v1372 v1377 _ _ _ hinv262 h64 (hG.rem hrem) h_v1366 h_v1372 h_v1377 as ⟨v1378, s263, hinv263, h_v1378⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1366 h_v1372 h_v1377 v1366 v1372 v1377
                    store_step with ih.eo__24str_5fmembership_5fstr s263 v1378 _ hinv263 h64 (hG.rem hrem) h_v1378 as ⟨v1379, s264, hinv264, h_v1379⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1378 v1378
                    ite_done hinv264 hG with (eo_ite_false_rep _ hx_1357 h_v1379)
                  · ite_branch hbv_1357
                    ite_stuck hinv246 hG with hx_1357)
                store_step with h_ite_v1380 as ⟨v1380, s247, hinv247, h_v1380⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_ite_v1380 h_v1356 hinv246 s246 v1356
                step as ⟨e_v1381, he_v1381⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s247 e_v1381 (by rw [he_v1381]; rfl) h_v1331 h_v1380 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1381, s248, hinv248, h_v1381⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 h_v1274 h_v1330 dropping h_v1331 h_v1380 he_v1381 hinv247 e_v1381 s247 v1331 v1380
                store_step with ih.eo__24str_5fre_5fconsume_5frec s248 v1274 v1330 v1381 _ _ _ hinv248 h64 (hG.rem hrem) h_v1274 h_v1330 h_v1381 as ⟨v1382, s249, hinv249, h_v1382⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 dropping h_v1274 h_v1330 h_v1381 hinv248 s248 v1274 v1330 v1381
                store_step with ih.eo__24str_5fmembership_5fstr s249 v1382 _ hinv249 h64 (hG.rem hrem) h_v1382 as ⟨v1383, s250, hinv250, h_v1383⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 dropping h_v1382 hinv249 s249 v1382
                store_step with ih.eo__24str_5fcollect s250 v1383 _ hinv250 h64 (hG.rem hrem) h_v1383 as ⟨v1384, s251, hinv251, h_v1384⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 h_v1223 dropping h_v1383 hinv250 s250 v1383
                step as ⟨e_v1385, he_v1385⟩
                store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s251 e_v1385 (by rw [he_v1385]; rfl) h_v1223 h_v1384 hinv251 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v1385, s252, hinv252, h_v1385⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1222 dropping h_v1223 h_v1384 he_v1385 hinv251 e_v1385 s251 v1223 v1384
                store_step with Store.apply_mk_rep s252 v1222 v1385 _ _ hinv252 h64 h_v1222 h_v1385 as ⟨v1386, s253, hinv253, h_v1386⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1222 h_v1385 hinv252 s252 v1222 v1385
                step as ⟨e_v1387, he_v1387⟩
                store_step with CtorSpec.eo_re_2e_2b_2b.construct s253 e_v1387 (by rw [he_v1387]; exact empty_args) hinv253 h64 as ⟨v1387, s254, hinv254, h_v1387⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 dropping he_v1387 hinv253 e_v1387 s253
                store_step with Store.literal_boolean_spec s254 true hinv254 h64 as ⟨v1388, s255, hinv255, h_v1388⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 dropping hinv254 s254
                step as ⟨e_v1389, he_v1389⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s255 e_v1389 (by rw [he_v1389]; exact empty_args) hinv255 h64 as ⟨v1389, s256, hinv256, h_v1389⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 dropping he_v1389 hinv255 e_v1389 s255
                store_step with Store.literal_boolean_spec s256 true hinv256 h64 as ⟨v1390, s257, hinv257, h_v1390⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping hinv256 s256
                step as ⟨e_v1391, he_v1391⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s257 e_v1391 (by rw [he_v1391]; exact empty_args) hinv257 h64 as ⟨v1391, s258, hinv258, h_v1391⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping he_v1391 hinv257 e_v1391 s257
                step as ⟨e_v1392, he_v1392⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s258 e_v1392 (by rw [he_v1392]; exact empty_args) hinv258 h64 as ⟨v1392, s259, hinv259, h_v1392⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping he_v1392 hinv258 e_v1392 s258
                step as ⟨e_v1393, he_v1393⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s259 e_v1393 (by rw [he_v1393]; rfl) h_v1392 h_a0 hinv259 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1393, s260, hinv260, h_v1393⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping h_v1392 he_v1393 hinv259 e_v1393 s259 v1392
                store_step with ih.eo__24str_5fflatten s260 v1393 _ hinv260 h64 (hG.rem hrem) h_v1393 as ⟨v1394, s261, hinv261, h_v1394⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping h_v1393 hinv260 s260 v1393
                step as ⟨e_v1395, he_v1395⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s261 e_v1395 (by rw [he_v1395]; rfl) h_v1391 h_v1394 hinv261 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1395, s262, hinv262, h_v1395⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1391 h_v1394 he_v1395 hinv261 e_v1395 s261 v1391 v1394
                store_step with Store.literal_boolean_spec s262 true hinv262 h64 as ⟨v1396, s263, hinv263, h_v1396⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping hinv262 s262
                store_step with ih.eo__24re_5fflatten s263 v1396 v2 _ _ hinv263 h64 (hG.rem hrem) h_v1396 h_v2 as ⟨v1397, s264, hinv264, h_v1397⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping h_v1396 hinv263 s263 v1396
                step as ⟨e_v1398, he_v1398⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s264 e_v1398 (by rw [he_v1398]; exact empty_args) hinv264 h64 as ⟨v1398, s265, hinv265, h_v1398⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 dropping he_v1398 hinv264 e_v1398 s264
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v1399, s266, hinv266, h_v1399⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 h_v1398 dropping hinv265 s265
                store_step with Store.apply_rep s266 v1398 v1399 _ _ hinv266 h64 h_v1398 h_v1399 (by ns_tac) (by ns_tac) as ⟨v1400, s267, hinv267, h_v1400⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 dropping h_v1398 h_v1399 hinv266 s266 v1398 v1399
                store_step with ih.eo__24re_5frev_5fmap_5frev s267 v1397 v1400 _ _ hinv267 h64 (hG.rem hrem) h_v1397 h_v1400 as ⟨v1401, s268, hinv268, h_v1401⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping h_v1397 h_v1400 hinv267 s267 v1397 v1400
                step as ⟨e_v1402, he_v1402⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s268 e_v1402 (by rw [he_v1402]; exact empty_args) hinv268 h64 as ⟨v1402, s269, hinv269, h_v1402⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 dropping he_v1402 hinv268 e_v1402 s268
                step as ⟨e_v1403, he_v1403⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s269 e_v1403 (by rw [he_v1403]; exact empty_args) hinv269 h64 as ⟨v1403, s270, hinv270, h_v1403⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping he_v1403 hinv269 e_v1403 s269
                step as ⟨e_v1404, he_v1404⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s270 e_v1404 (by rw [he_v1404]; rfl) h_v1403 h_a0 hinv270 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1404, s271, hinv271, h_v1404⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping h_v1403 he_v1404 hinv270 e_v1404 s270 v1403
                store_step with ih.eo__24str_5fflatten s271 v1404 _ hinv271 h64 (hG.rem hrem) h_v1404 as ⟨v1405, s272, hinv272, h_v1405⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping h_v1404 hinv271 s271 v1404
                step as ⟨e_v1406, he_v1406⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s272 e_v1406 (by rw [he_v1406]; rfl) h_v1402 h_v1405 hinv272 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1406, s273, hinv273, h_v1406⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 dropping h_v1402 h_v1405 he_v1406 hinv272 e_v1406 s272 v1402 v1405
                store_step with ih.eo__24str_5fre_5fconsume_5frec s273 v1395 v1401 v1406 _ _ _ hinv273 h64 (hG.rem hrem) h_v1395 h_v1401 h_v1406 as ⟨v1407, s274, hinv274, h_v1407⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1395 h_v1401 h_v1406 hinv273 s273 v1395 v1401 v1406
                store_step with ih.eo__24str_5fmembership_5fre s274 v1407 _ hinv274 h64 (hG.rem hrem) h_v1407 as ⟨v1408, s275, hinv275, h_v1408⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1407 hinv274 s274 v1407
                step as ⟨e_v1409, he_v1409⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s275 e_v1409 (by rw [he_v1409]; exact empty_args) hinv275 h64 as ⟨v1409, s276, hinv276, h_v1409⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 dropping he_v1409 hinv275 e_v1409 s275
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s276 _ _ rfl hinv276 h64 as ⟨v1410, s277, hinv277, h_v1410⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 h_v1409 dropping hinv276 s276
                store_step with Store.apply_rep s277 v1409 v1410 _ _ hinv277 h64 h_v1409 h_v1410 (by ns_tac) (by ns_tac) as ⟨v1411, s278, hinv278, h_v1411⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 dropping h_v1409 h_v1410 hinv277 s277 v1409 v1410
                step as ⟨e_v1412, he_v1412⟩
                store_step with Store.builtin_spec_eq s278 e_v1412 (by rw [he_v1412]; rfl) h_v1408 h_v1411 hinv278 h64 as ⟨v1412, s279, hinv279, h_v1412⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1408 h_v1411 he_v1412 hinv278 e_v1412 s278 v1408 v1411
                step as ⟨e_v1413, he_v1413⟩
                store_step with Store.builtin_spec_not s279 e_v1413 (by rw [he_v1413]; rfl) h_v1412 hinv279 h64 as ⟨v1413, s280, hinv280, h_v1413⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1412 he_v1413 hinv279 e_v1413 s279 v1412
                step as ⟨e_v1414, he_v1414⟩
                store_step with Store.builtin_spec_and s280 e_v1414 (by rw [he_v1414]; rfl) h_v1390 h_v1413 hinv280 h64 as ⟨v1414, s281, hinv281, h_v1414⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1390 h_v1413 he_v1414 hinv280 e_v1414 s280 v1390 v1413
                have h_ite_v1438 := (show if_97_eo__24str_5fre_5fconsume s281 v1414 a0 v2 ⦃ r s' => s'.Inv ∧ s281.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_97_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s281
                  rcases Store.boolean_value_term h_v1414 with ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩
                  · ite_branch hbv_1415
                    step as ⟨e_v1415, he_v1415⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s281 e_v1415 (by rw [he_v1415]; exact empty_args) hinv281 h64 as ⟨v1415, s282, hinv282, h_v1415⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1414 he_v1415 e_v1415 v1414
                    step as ⟨e_v1416, he_v1416⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s282 e_v1416 (by rw [he_v1416]; exact empty_args) hinv282 h64 as ⟨v1416, s283, hinv283, h_v1416⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1415 dropping he_v1416 e_v1416
                    step as ⟨e_v1417, he_v1417⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v1417 (by rw [he_v1417]; rfl) h_v1416 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1417, s284, hinv284, h_v1417⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1415 dropping h_v1416 he_v1417 e_v1417 v1416
                    store_step with ih.eo__24str_5fflatten s284 v1417 _ hinv284 h64 (hG.rem hrem) h_v1417 as ⟨v1418, s285, hinv285, h_v1418⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1415 dropping h_v1417 v1417
                    step as ⟨e_v1419, he_v1419⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v1419 (by rw [he_v1419]; rfl) h_v1415 h_v1418 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1419, s286, hinv286, h_v1419⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1415 h_v1418 he_v1419 e_v1419 v1415 v1418
                    ite_done hinv286 hG with (eo_ite_true_rep _ hx_1415 h_v1419)
                  · ite_branch hbv_1415
                    step as ⟨e_v1420, he_v1420⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s281 e_v1420 (by rw [he_v1420]; exact empty_args) hinv281 h64 as ⟨v1420, s282, hinv282, h_v1420⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1414 he_v1420 e_v1420 v1414
                    step as ⟨e_v1421, he_v1421⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s282 e_v1421 (by rw [he_v1421]; exact empty_args) hinv282 h64 as ⟨v1421, s283, hinv283, h_v1421⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1420 dropping he_v1421 e_v1421
                    step as ⟨e_v1422, he_v1422⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v1422 (by rw [he_v1422]; rfl) h_v1421 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1422, s284, hinv284, h_v1422⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1420 dropping h_v1421 he_v1422 e_v1422 v1421
                    store_step with ih.eo__24str_5fflatten s284 v1422 _ hinv284 h64 (hG.rem hrem) h_v1422 as ⟨v1423, s285, hinv285, h_v1423⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1420 dropping h_v1422 v1422
                    step as ⟨e_v1424, he_v1424⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v1424 (by rw [he_v1424]; rfl) h_v1420 h_v1423 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1424, s286, hinv286, h_v1424⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1420 h_v1423 he_v1424 e_v1424 v1420 v1423
                    store_step with Store.literal_boolean_spec s286 true hinv286 h64 as ⟨v1425, s287, hinv287, h_v1425⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 dropping
                    store_step with ih.eo__24re_5fflatten s287 v1425 v2 _ _ hinv287 h64 (hG.rem hrem) h_v1425 h_v2 as ⟨v1426, s288, hinv288, h_v1426⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 dropping h_v1425 v1425
                    step as ⟨e_v1427, he_v1427⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s288 e_v1427 (by rw [he_v1427]; exact empty_args) hinv288 h64 as ⟨v1427, s289, hinv289, h_v1427⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1426 dropping he_v1427 e_v1427
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s289 _ _ rfl hinv289 h64 as ⟨v1428, s290, hinv290, h_v1428⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1426 h_v1427 dropping
                    store_step with Store.apply_rep s290 v1427 v1428 _ _ hinv290 h64 h_v1427 h_v1428 (by ns_tac) (by ns_tac) as ⟨v1429, s291, hinv291, h_v1429⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1426 dropping h_v1427 h_v1428 v1427 v1428
                    store_step with ih.eo__24re_5frev_5fmap_5frev s291 v1426 v1429 _ _ hinv291 h64 (hG.rem hrem) h_v1426 h_v1429 as ⟨v1430, s292, hinv292, h_v1430⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 dropping h_v1426 h_v1429 v1426 v1429
                    step as ⟨e_v1431, he_v1431⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s292 e_v1431 (by rw [he_v1431]; exact empty_args) hinv292 h64 as ⟨v1431, s293, hinv293, h_v1431⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1430 dropping he_v1431 e_v1431
                    step as ⟨e_v1432, he_v1432⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s293 e_v1432 (by rw [he_v1432]; exact empty_args) hinv293 h64 as ⟨v1432, s294, hinv294, h_v1432⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1430 h_v1431 dropping he_v1432 e_v1432
                    step as ⟨e_v1433, he_v1433⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s294 e_v1433 (by rw [he_v1433]; rfl) h_v1432 h_a0 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1433, s295, hinv295, h_v1433⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1430 h_v1431 dropping h_v1432 he_v1433 e_v1433 v1432
                    store_step with ih.eo__24str_5fflatten s295 v1433 _ hinv295 h64 (hG.rem hrem) h_v1433 as ⟨v1434, s296, hinv296, h_v1434⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1430 h_v1431 dropping h_v1433 v1433
                    step as ⟨e_v1435, he_v1435⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s296 e_v1435 (by rw [he_v1435]; rfl) h_v1431 h_v1434 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1435, s297, hinv297, h_v1435⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 h_v1424 h_v1430 dropping h_v1431 h_v1434 he_v1435 e_v1435 v1431 v1434
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s297 v1424 v1430 v1435 _ _ _ hinv297 h64 (hG.rem hrem) h_v1424 h_v1430 h_v1435 as ⟨v1436, s298, hinv298, h_v1436⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1424 h_v1430 h_v1435 v1424 v1430 v1435
                    store_step with ih.eo__24str_5fmembership_5fstr s298 v1436 _ hinv298 h64 (hG.rem hrem) h_v1436 as ⟨v1437, s299, hinv299, h_v1437⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1436 v1436
                    ite_done hinv299 hG with (eo_ite_false_rep _ hx_1415 h_v1437)
                  · ite_branch hbv_1415
                    ite_stuck hinv281 hG with hx_1415)
                store_step with h_ite_v1438 as ⟨v1438, s282, hinv282, h_v1438⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_ite_v1438 h_v1414 hinv281 s281 v1414
                step as ⟨e_v1439, he_v1439⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s282 e_v1439 (by rw [he_v1439]; rfl) h_v1389 h_v1438 hinv282 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1439, s283, hinv283, h_v1439⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 dropping h_v1389 h_v1438 he_v1439 hinv282 e_v1439 s282 v1389 v1438
                store_step with Store.literal_boolean_spec s283 true hinv283 h64 as ⟨v1440, s284, hinv284, h_v1440⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 dropping hinv283 s283
                store_step with Store.literal_boolean_spec s284 true hinv284 h64 as ⟨v1441, s285, hinv285, h_v1441⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping hinv284 s284
                step as ⟨e_v1442, he_v1442⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s285 e_v1442 (by rw [he_v1442]; exact empty_args) hinv285 h64 as ⟨v1442, s286, hinv286, h_v1442⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping he_v1442 hinv285 e_v1442 s285
                step as ⟨e_v1443, he_v1443⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s286 e_v1443 (by rw [he_v1443]; exact empty_args) hinv286 h64 as ⟨v1443, s287, hinv287, h_v1443⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping he_v1443 hinv286 e_v1443 s286
                step as ⟨e_v1444, he_v1444⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s287 e_v1444 (by rw [he_v1444]; rfl) h_v1443 h_a0 hinv287 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1444, s288, hinv288, h_v1444⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping h_v1443 he_v1444 hinv287 e_v1444 s287 v1443
                store_step with ih.eo__24str_5fflatten s288 v1444 _ hinv288 h64 (hG.rem hrem) h_v1444 as ⟨v1445, s289, hinv289, h_v1445⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping h_v1444 hinv288 s288 v1444
                step as ⟨e_v1446, he_v1446⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s289 e_v1446 (by rw [he_v1446]; rfl) h_v1442 h_v1445 hinv289 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1446, s290, hinv290, h_v1446⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1442 h_v1445 he_v1446 hinv289 e_v1446 s289 v1442 v1445
                store_step with Store.literal_boolean_spec s290 true hinv290 h64 as ⟨v1447, s291, hinv291, h_v1447⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping hinv290 s290
                store_step with ih.eo__24re_5fflatten s291 v1447 v2 _ _ hinv291 h64 (hG.rem hrem) h_v1447 h_v2 as ⟨v1448, s292, hinv292, h_v1448⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping h_v1447 hinv291 s291 v1447
                step as ⟨e_v1449, he_v1449⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s292 e_v1449 (by rw [he_v1449]; exact empty_args) hinv292 h64 as ⟨v1449, s293, hinv293, h_v1449⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 dropping he_v1449 hinv292 e_v1449 s292
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s293 _ _ rfl hinv293 h64 as ⟨v1450, s294, hinv294, h_v1450⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 h_v1449 dropping hinv293 s293
                store_step with Store.apply_rep s294 v1449 v1450 _ _ hinv294 h64 h_v1449 h_v1450 (by ns_tac) (by ns_tac) as ⟨v1451, s295, hinv295, h_v1451⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 dropping h_v1449 h_v1450 hinv294 s294 v1449 v1450
                store_step with ih.eo__24re_5frev_5fmap_5frev s295 v1448 v1451 _ _ hinv295 h64 (hG.rem hrem) h_v1448 h_v1451 as ⟨v1452, s296, hinv296, h_v1452⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping h_v1448 h_v1451 hinv295 s295 v1448 v1451
                step as ⟨e_v1453, he_v1453⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s296 e_v1453 (by rw [he_v1453]; exact empty_args) hinv296 h64 as ⟨v1453, s297, hinv297, h_v1453⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 dropping he_v1453 hinv296 e_v1453 s296
                step as ⟨e_v1454, he_v1454⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s297 e_v1454 (by rw [he_v1454]; exact empty_args) hinv297 h64 as ⟨v1454, s298, hinv298, h_v1454⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping he_v1454 hinv297 e_v1454 s297
                step as ⟨e_v1455, he_v1455⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s298 e_v1455 (by rw [he_v1455]; rfl) h_v1454 h_a0 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1455, s299, hinv299, h_v1455⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping h_v1454 he_v1455 hinv298 e_v1455 s298 v1454
                store_step with ih.eo__24str_5fflatten s299 v1455 _ hinv299 h64 (hG.rem hrem) h_v1455 as ⟨v1456, s300, hinv300, h_v1456⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping h_v1455 hinv299 s299 v1455
                step as ⟨e_v1457, he_v1457⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s300 e_v1457 (by rw [he_v1457]; rfl) h_v1453 h_v1456 hinv300 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1457, s301, hinv301, h_v1457⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 dropping h_v1453 h_v1456 he_v1457 hinv300 e_v1457 s300 v1453 v1456
                store_step with ih.eo__24str_5fre_5fconsume_5frec s301 v1446 v1452 v1457 _ _ _ hinv301 h64 (hG.rem hrem) h_v1446 h_v1452 h_v1457 as ⟨v1458, s302, hinv302, h_v1458⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1446 h_v1452 h_v1457 hinv301 s301 v1446 v1452 v1457
                store_step with ih.eo__24str_5fmembership_5fre s302 v1458 _ hinv302 h64 (hG.rem hrem) h_v1458 as ⟨v1459, s303, hinv303, h_v1459⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1458 hinv302 s302 v1458
                step as ⟨e_v1460, he_v1460⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s303 e_v1460 (by rw [he_v1460]; exact empty_args) hinv303 h64 as ⟨v1460, s304, hinv304, h_v1460⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 dropping he_v1460 hinv303 e_v1460 s303
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s304 _ _ rfl hinv304 h64 as ⟨v1461, s305, hinv305, h_v1461⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 h_v1460 dropping hinv304 s304
                store_step with Store.apply_rep s305 v1460 v1461 _ _ hinv305 h64 h_v1460 h_v1461 (by ns_tac) (by ns_tac) as ⟨v1462, s306, hinv306, h_v1462⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 dropping h_v1460 h_v1461 hinv305 s305 v1460 v1461
                step as ⟨e_v1463, he_v1463⟩
                store_step with Store.builtin_spec_eq s306 e_v1463 (by rw [he_v1463]; rfl) h_v1459 h_v1462 hinv306 h64 as ⟨v1463, s307, hinv307, h_v1463⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1459 h_v1462 he_v1463 hinv306 e_v1463 s306 v1459 v1462
                step as ⟨e_v1464, he_v1464⟩
                store_step with Store.builtin_spec_not s307 e_v1464 (by rw [he_v1464]; rfl) h_v1463 hinv307 h64 as ⟨v1464, s308, hinv308, h_v1464⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1463 he_v1464 hinv307 e_v1464 s307 v1463
                step as ⟨e_v1465, he_v1465⟩
                store_step with Store.builtin_spec_and s308 e_v1465 (by rw [he_v1465]; rfl) h_v1441 h_v1464 hinv308 h64 as ⟨v1465, s309, hinv309, h_v1465⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1441 h_v1464 he_v1465 hinv308 e_v1465 s308 v1441 v1464
                have h_ite_v1490 := (show if_99_eo__24str_5fre_5fconsume s309 v1465 v2 a0 ⦃ r s' => s'.Inv ∧ s309.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_99_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s309
                  rcases Store.boolean_value_term h_v1465 with ⟨hx_1466, hbv_1466⟩ | ⟨hx_1466, hbv_1466⟩ | ⟨hx_1466, hbv_1466⟩
                  · ite_branch hbv_1466
                    store_step with Store.literal_boolean_spec s309 true hinv309 h64 as ⟨v1466, s310, hinv310, h_v1466⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1465 v1465
                    store_step with ih.eo__24re_5fflatten s310 v1466 v2 _ _ hinv310 h64 (hG.rem hrem) h_v1466 h_v2 as ⟨v1467, s311, hinv311, h_v1467⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1466 v1466
                    step as ⟨e_v1468, he_v1468⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s311 e_v1468 (by rw [he_v1468]; exact empty_args) hinv311 h64 as ⟨v1468, s312, hinv312, h_v1468⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1467 dropping he_v1468 e_v1468
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s312 _ _ rfl hinv312 h64 as ⟨v1469, s313, hinv313, h_v1469⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1467 h_v1468 dropping
                    store_step with Store.apply_rep s313 v1468 v1469 _ _ hinv313 h64 h_v1468 h_v1469 (by ns_tac) (by ns_tac) as ⟨v1470, s314, hinv314, h_v1470⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1467 dropping h_v1468 h_v1469 v1468 v1469
                    store_step with ih.eo__24re_5frev_5fmap_5frev s314 v1467 v1470 _ _ hinv314 h64 (hG.rem hrem) h_v1467 h_v1470 as ⟨v1471, s315, hinv315, h_v1471⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1467 h_v1470 v1467 v1470
                    ite_done hinv315 hG with (eo_ite_true_rep _ hx_1466 h_v1471)
                  · ite_branch hbv_1466
                    step as ⟨e_v1472, he_v1472⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s309 e_v1472 (by rw [he_v1472]; exact empty_args) hinv309 h64 as ⟨v1472, s310, hinv310, h_v1472⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1465 he_v1472 e_v1472 v1465
                    step as ⟨e_v1473, he_v1473⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s310 e_v1473 (by rw [he_v1473]; exact empty_args) hinv310 h64 as ⟨v1473, s311, hinv311, h_v1473⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1472 dropping he_v1473 e_v1473
                    step as ⟨e_v1474, he_v1474⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s311 e_v1474 (by rw [he_v1474]; rfl) h_v1473 h_a0 hinv311 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1474, s312, hinv312, h_v1474⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1472 dropping h_v1473 he_v1474 e_v1474 v1473
                    store_step with ih.eo__24str_5fflatten s312 v1474 _ hinv312 h64 (hG.rem hrem) h_v1474 as ⟨v1475, s313, hinv313, h_v1475⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1472 dropping h_v1474 v1474
                    step as ⟨e_v1476, he_v1476⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s313 e_v1476 (by rw [he_v1476]; rfl) h_v1472 h_v1475 hinv313 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1476, s314, hinv314, h_v1476⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1472 h_v1475 he_v1476 e_v1476 v1472 v1475
                    store_step with Store.literal_boolean_spec s314 true hinv314 h64 as ⟨v1477, s315, hinv315, h_v1477⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 dropping
                    store_step with ih.eo__24re_5fflatten s315 v1477 v2 _ _ hinv315 h64 (hG.rem hrem) h_v1477 h_v2 as ⟨v1478, s316, hinv316, h_v1478⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 dropping h_v1477 v1477
                    step as ⟨e_v1479, he_v1479⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s316 e_v1479 (by rw [he_v1479]; exact empty_args) hinv316 h64 as ⟨v1479, s317, hinv317, h_v1479⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1478 dropping he_v1479 e_v1479
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s317 _ _ rfl hinv317 h64 as ⟨v1480, s318, hinv318, h_v1480⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1478 h_v1479 dropping
                    store_step with Store.apply_rep s318 v1479 v1480 _ _ hinv318 h64 h_v1479 h_v1480 (by ns_tac) (by ns_tac) as ⟨v1481, s319, hinv319, h_v1481⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1478 dropping h_v1479 h_v1480 v1479 v1480
                    store_step with ih.eo__24re_5frev_5fmap_5frev s319 v1478 v1481 _ _ hinv319 h64 (hG.rem hrem) h_v1478 h_v1481 as ⟨v1482, s320, hinv320, h_v1482⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 dropping h_v1478 h_v1481 v1478 v1481
                    step as ⟨e_v1483, he_v1483⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s320 e_v1483 (by rw [he_v1483]; exact empty_args) hinv320 h64 as ⟨v1483, s321, hinv321, h_v1483⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1482 dropping he_v1483 e_v1483
                    step as ⟨e_v1484, he_v1484⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s321 e_v1484 (by rw [he_v1484]; exact empty_args) hinv321 h64 as ⟨v1484, s322, hinv322, h_v1484⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1482 h_v1483 dropping he_v1484 e_v1484
                    step as ⟨e_v1485, he_v1485⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s322 e_v1485 (by rw [he_v1485]; rfl) h_v1484 h_a0 hinv322 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1485, s323, hinv323, h_v1485⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1482 h_v1483 dropping h_v1484 he_v1485 e_v1485 v1484
                    store_step with ih.eo__24str_5fflatten s323 v1485 _ hinv323 h64 (hG.rem hrem) h_v1485 as ⟨v1486, s324, hinv324, h_v1486⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1482 h_v1483 dropping h_v1485 v1485
                    step as ⟨e_v1487, he_v1487⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s324 e_v1487 (by rw [he_v1487]; rfl) h_v1483 h_v1486 hinv324 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1487, s325, hinv325, h_v1487⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1476 h_v1482 dropping h_v1483 h_v1486 he_v1487 e_v1487 v1483 v1486
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s325 v1476 v1482 v1487 _ _ _ hinv325 h64 (hG.rem hrem) h_v1476 h_v1482 h_v1487 as ⟨v1488, s326, hinv326, h_v1488⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1476 h_v1482 h_v1487 v1476 v1482 v1487
                    store_step with ih.eo__24str_5fmembership_5fre s326 v1488 _ hinv326 h64 (hG.rem hrem) h_v1488 as ⟨v1489, s327, hinv327, h_v1489⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1488 v1488
                    ite_done hinv327 hG with (eo_ite_false_rep _ hx_1466 h_v1489)
                  · ite_branch hbv_1466
                    ite_stuck hinv309 hG with hx_1466)
                store_step with h_ite_v1490 as ⟨v1490, s310, hinv310, h_v1490⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_ite_v1490 h_v1465 hinv309 s309 v1465
                store_step with ih.eo__24re_5fflatten s310 v1440 v1490 _ _ hinv310 h64 (hG.rem hrem) h_v1440 h_v1490 as ⟨v1491, s311, hinv311, h_v1491⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 dropping h_v1440 h_v1490 hinv310 s310 v1440 v1490
                step as ⟨e_v1492, he_v1492⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s311 e_v1492 (by rw [he_v1492]; exact empty_args) hinv311 h64 as ⟨v1492, s312, hinv312, h_v1492⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 dropping he_v1492 hinv311 e_v1492 s311
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s312 _ _ rfl hinv312 h64 as ⟨v1493, s313, hinv313, h_v1493⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 h_v1492 dropping hinv312 s312
                store_step with Store.apply_rep s313 v1492 v1493 _ _ hinv313 h64 h_v1492 h_v1493 (by ns_tac) (by ns_tac) as ⟨v1494, s314, hinv314, h_v1494⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 dropping h_v1492 h_v1493 hinv313 s313 v1492 v1493
                store_step with ih.eo__24re_5frev_5fmap_5frev s314 v1491 v1494 _ _ hinv314 h64 (hG.rem hrem) h_v1491 h_v1494 as ⟨v1495, s315, hinv315, h_v1495⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 dropping h_v1491 h_v1494 hinv314 s314 v1491 v1494
                step as ⟨e_v1496, he_v1496⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s315 e_v1496 (by rw [he_v1496]; exact empty_args) hinv315 h64 as ⟨v1496, s316, hinv316, h_v1496⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 dropping he_v1496 hinv315 e_v1496 s315
                store_step with Store.literal_boolean_spec s316 true hinv316 h64 as ⟨v1497, s317, hinv317, h_v1497⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping hinv316 s316
                step as ⟨e_v1498, he_v1498⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s317 e_v1498 (by rw [he_v1498]; exact empty_args) hinv317 h64 as ⟨v1498, s318, hinv318, h_v1498⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping he_v1498 hinv317 e_v1498 s317
                step as ⟨e_v1499, he_v1499⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s318 e_v1499 (by rw [he_v1499]; exact empty_args) hinv318 h64 as ⟨v1499, s319, hinv319, h_v1499⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping he_v1499 hinv318 e_v1499 s318
                step as ⟨e_v1500, he_v1500⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s319 e_v1500 (by rw [he_v1500]; rfl) h_v1499 h_a0 hinv319 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1500, s320, hinv320, h_v1500⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping h_v1499 he_v1500 hinv319 e_v1500 s319 v1499
                store_step with ih.eo__24str_5fflatten s320 v1500 _ hinv320 h64 (hG.rem hrem) h_v1500 as ⟨v1501, s321, hinv321, h_v1501⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping h_v1500 hinv320 s320 v1500
                step as ⟨e_v1502, he_v1502⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s321 e_v1502 (by rw [he_v1502]; rfl) h_v1498 h_v1501 hinv321 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1502, s322, hinv322, h_v1502⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1498 h_v1501 he_v1502 hinv321 e_v1502 s321 v1498 v1501
                store_step with Store.literal_boolean_spec s322 true hinv322 h64 as ⟨v1503, s323, hinv323, h_v1503⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping hinv322 s322
                store_step with ih.eo__24re_5fflatten s323 v1503 v2 _ _ hinv323 h64 (hG.rem hrem) h_v1503 h_v2 as ⟨v1504, s324, hinv324, h_v1504⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping h_v1503 hinv323 s323 v1503
                step as ⟨e_v1505, he_v1505⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s324 e_v1505 (by rw [he_v1505]; exact empty_args) hinv324 h64 as ⟨v1505, s325, hinv325, h_v1505⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 dropping he_v1505 hinv324 e_v1505 s324
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s325 _ _ rfl hinv325 h64 as ⟨v1506, s326, hinv326, h_v1506⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 h_v1505 dropping hinv325 s325
                store_step with Store.apply_rep s326 v1505 v1506 _ _ hinv326 h64 h_v1505 h_v1506 (by ns_tac) (by ns_tac) as ⟨v1507, s327, hinv327, h_v1507⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 dropping h_v1505 h_v1506 hinv326 s326 v1505 v1506
                store_step with ih.eo__24re_5frev_5fmap_5frev s327 v1504 v1507 _ _ hinv327 h64 (hG.rem hrem) h_v1504 h_v1507 as ⟨v1508, s328, hinv328, h_v1508⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping h_v1504 h_v1507 hinv327 s327 v1504 v1507
                step as ⟨e_v1509, he_v1509⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s328 e_v1509 (by rw [he_v1509]; exact empty_args) hinv328 h64 as ⟨v1509, s329, hinv329, h_v1509⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 dropping he_v1509 hinv328 e_v1509 s328
                step as ⟨e_v1510, he_v1510⟩
                store_step with CtorSpec.eo_str_2e_2b_2b.construct s329 e_v1510 (by rw [he_v1510]; exact empty_args) hinv329 h64 as ⟨v1510, s330, hinv330, h_v1510⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping he_v1510 hinv329 e_v1510 s329
                step as ⟨e_v1511, he_v1511⟩
                store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s330 e_v1511 (by rw [he_v1511]; rfl) h_v1510 h_a0 hinv330 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1511, s331, hinv331, h_v1511⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping h_v1510 he_v1511 hinv330 e_v1511 s330 v1510
                store_step with ih.eo__24str_5fflatten s331 v1511 _ hinv331 h64 (hG.rem hrem) h_v1511 as ⟨v1512, s332, hinv332, h_v1512⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping h_v1511 hinv331 s331 v1511
                step as ⟨e_v1513, he_v1513⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s332 e_v1513 (by rw [he_v1513]; rfl) h_v1509 h_v1512 hinv332 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1513, s333, hinv333, h_v1513⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 dropping h_v1509 h_v1512 he_v1513 hinv332 e_v1513 s332 v1509 v1512
                store_step with ih.eo__24str_5fre_5fconsume_5frec s333 v1502 v1508 v1513 _ _ _ hinv333 h64 (hG.rem hrem) h_v1502 h_v1508 h_v1513 as ⟨v1514, s334, hinv334, h_v1514⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1502 h_v1508 h_v1513 hinv333 s333 v1502 v1508 v1513
                store_step with ih.eo__24str_5fmembership_5fre s334 v1514 _ hinv334 h64 (hG.rem hrem) h_v1514 as ⟨v1515, s335, hinv335, h_v1515⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1514 hinv334 s334 v1514
                step as ⟨e_v1516, he_v1516⟩
                store_step with CtorSpec.eo_str_2eto_5fre.construct s335 e_v1516 (by rw [he_v1516]; exact empty_args) hinv335 h64 as ⟨v1516, s336, hinv336, h_v1516⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 dropping he_v1516 hinv335 e_v1516 s335
                try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                store_step with Store.literal_str_vec_spec s336 _ _ rfl hinv336 h64 as ⟨v1517, s337, hinv337, h_v1517⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 h_v1516 dropping hinv336 s336
                store_step with Store.apply_rep s337 v1516 v1517 _ _ hinv337 h64 h_v1516 h_v1517 (by ns_tac) (by ns_tac) as ⟨v1518, s338, hinv338, h_v1518⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 dropping h_v1516 h_v1517 hinv337 s337 v1516 v1517
                step as ⟨e_v1519, he_v1519⟩
                store_step with Store.builtin_spec_eq s338 e_v1519 (by rw [he_v1519]; rfl) h_v1515 h_v1518 hinv338 h64 as ⟨v1519, s339, hinv339, h_v1519⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1515 h_v1518 he_v1519 hinv338 e_v1519 s338 v1515 v1518
                step as ⟨e_v1520, he_v1520⟩
                store_step with Store.builtin_spec_not s339 e_v1520 (by rw [he_v1520]; rfl) h_v1519 hinv339 h64 as ⟨v1520, s340, hinv340, h_v1520⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1519 he_v1520 hinv339 e_v1520 s339 v1519
                step as ⟨e_v1521, he_v1521⟩
                store_step with Store.builtin_spec_and s340 e_v1521 (by rw [he_v1521]; rfl) h_v1497 h_v1520 hinv340 h64 as ⟨v1521, s341, hinv341, h_v1521⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1497 h_v1520 he_v1521 hinv340 e_v1521 s340 v1497 v1520
                have h_ite_v1545 := (show if_101_eo__24str_5fre_5fconsume s341 v1521 a0 v2 ⦃ r s' => s'.Inv ∧ s341.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                  unfold if_101_eo__24str_5fre_5fconsume
                  have hrem := (hG.rem hrem)
                  have hG := Store.Grows.refl s341
                  rcases Store.boolean_value_term h_v1521 with ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩
                  · ite_branch hbv_1522
                    step as ⟨e_v1522, he_v1522⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s341 e_v1522 (by rw [he_v1522]; exact empty_args) hinv341 h64 as ⟨v1522, s342, hinv342, h_v1522⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1521 he_v1522 e_v1522 v1521
                    step as ⟨e_v1523, he_v1523⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s342 e_v1523 (by rw [he_v1523]; exact empty_args) hinv342 h64 as ⟨v1523, s343, hinv343, h_v1523⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1522 dropping he_v1523 e_v1523
                    step as ⟨e_v1524, he_v1524⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s343 e_v1524 (by rw [he_v1524]; rfl) h_v1523 h_a0 hinv343 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1524, s344, hinv344, h_v1524⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1522 dropping h_v1523 he_v1524 e_v1524 v1523
                    store_step with ih.eo__24str_5fflatten s344 v1524 _ hinv344 h64 (hG.rem hrem) h_v1524 as ⟨v1525, s345, hinv345, h_v1525⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1522 dropping h_v1524 v1524
                    step as ⟨e_v1526, he_v1526⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s345 e_v1526 (by rw [he_v1526]; rfl) h_v1522 h_v1525 hinv345 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1526, s346, hinv346, h_v1526⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1522 h_v1525 he_v1526 e_v1526 v1522 v1525
                    ite_done hinv346 hG with (eo_ite_true_rep _ hx_1522 h_v1526)
                  · ite_branch hbv_1522
                    step as ⟨e_v1527, he_v1527⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s341 e_v1527 (by rw [he_v1527]; exact empty_args) hinv341 h64 as ⟨v1527, s342, hinv342, h_v1527⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1521 he_v1527 e_v1527 v1521
                    step as ⟨e_v1528, he_v1528⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s342 e_v1528 (by rw [he_v1528]; exact empty_args) hinv342 h64 as ⟨v1528, s343, hinv343, h_v1528⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1527 dropping he_v1528 e_v1528
                    step as ⟨e_v1529, he_v1529⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s343 e_v1529 (by rw [he_v1529]; rfl) h_v1528 h_a0 hinv343 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1529, s344, hinv344, h_v1529⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1527 dropping h_v1528 he_v1529 e_v1529 v1528
                    store_step with ih.eo__24str_5fflatten s344 v1529 _ hinv344 h64 (hG.rem hrem) h_v1529 as ⟨v1530, s345, hinv345, h_v1530⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1527 dropping h_v1529 v1529
                    step as ⟨e_v1531, he_v1531⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s345 e_v1531 (by rw [he_v1531]; rfl) h_v1527 h_v1530 hinv345 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1531, s346, hinv346, h_v1531⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1527 h_v1530 he_v1531 e_v1531 v1527 v1530
                    store_step with Store.literal_boolean_spec s346 true hinv346 h64 as ⟨v1532, s347, hinv347, h_v1532⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 dropping
                    store_step with ih.eo__24re_5fflatten s347 v1532 v2 _ _ hinv347 h64 (hG.rem hrem) h_v1532 h_v2 as ⟨v1533, s348, hinv348, h_v1533⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 dropping h_v1532 v1532
                    step as ⟨e_v1534, he_v1534⟩
                    store_step with CtorSpec.eo_str_2eto_5fre.construct s348 e_v1534 (by rw [he_v1534]; exact empty_args) hinv348 h64 as ⟨v1534, s349, hinv349, h_v1534⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1533 dropping he_v1534 e_v1534
                    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
                    store_step with Store.literal_str_vec_spec s349 _ _ rfl hinv349 h64 as ⟨v1535, s350, hinv350, h_v1535⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1533 h_v1534 dropping hinv349 s349
                    store_step with Store.apply_rep s350 v1534 v1535 _ _ hinv350 h64 h_v1534 h_v1535 (by ns_tac) (by ns_tac) as ⟨v1536, s351, hinv351, h_v1536⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1533 dropping h_v1534 h_v1535 hinv350 s350 v1534 v1535
                    store_step with ih.eo__24re_5frev_5fmap_5frev s351 v1533 v1536 _ _ hinv351 h64 (hG.rem hrem) h_v1533 h_v1536 as ⟨v1537, s352, hinv352, h_v1537⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 dropping h_v1533 h_v1536 hinv351 s351 v1533 v1536
                    step as ⟨e_v1538, he_v1538⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s352 e_v1538 (by rw [he_v1538]; exact empty_args) hinv352 h64 as ⟨v1538, s353, hinv353, h_v1538⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1537 dropping he_v1538 hinv352 e_v1538 s352
                    step as ⟨e_v1539, he_v1539⟩
                    store_step with CtorSpec.eo_str_2e_2b_2b.construct s353 e_v1539 (by rw [he_v1539]; exact empty_args) hinv353 h64 as ⟨v1539, s354, hinv354, h_v1539⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1537 h_v1538 dropping he_v1539 hinv353 e_v1539 s353
                    step as ⟨e_v1540, he_v1540⟩
                    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s354 e_v1540 (by rw [he_v1540]; rfl) h_v1539 h_a0 hinv354 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1540, s355, hinv355, h_v1540⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1537 h_v1538 dropping h_a0 h_v1539 he_v1540 hinv354 e_v1540 s354 v1539
                    store_step with ih.eo__24str_5fflatten s355 v1540 _ hinv355 h64 (hG.rem hrem) h_v1540 as ⟨v1541, s356, hinv356, h_v1541⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1537 h_v1538 dropping h_v1540 hinv355 s355 v1540
                    step as ⟨e_v1542, he_v1542⟩
                    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s356 e_v1542 (by rw [he_v1542]; rfl) h_v1538 h_v1541 hinv356 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1542, s357, hinv357, h_v1542⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1531 h_v1537 dropping h_v1538 h_v1541 he_v1542 hinv356 e_v1542 s356 v1538 v1541
                    store_step with ih.eo__24str_5fre_5fconsume_5frec s357 v1531 v1537 v1542 _ _ _ hinv357 h64 (hG.rem hrem) h_v1531 h_v1537 h_v1542 as ⟨v1543, s358, hinv358, h_v1543⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1531 h_v1537 h_v1542 hinv357 s357 v1531 v1537 v1542
                    store_step with ih.eo__24str_5fmembership_5fstr s358 v1543 _ hinv358 h64 (hG.rem hrem) h_v1543 as ⟨v1544, s359, hinv359, h_v1544⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1543 hinv358 s358 v1543
                    ite_done hinv359 hG with (eo_ite_false_rep _ hx_1522 h_v1544)
                  · ite_branch hbv_1522
                    ite_stuck hinv341 hG with hx_1522)
                store_step with h_ite_v1545 as ⟨v1545, s342, hinv342, h_v1545⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_a0 h_ite_v1545 h_v1521 hinv341 s341 v1521
                step as ⟨e_v1546, he_v1546⟩
                store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s342 e_v1546 (by rw [he_v1546]; rfl) h_v1496 h_v1545 hinv342 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1546, s343, hinv343, h_v1546⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 dropping h_v1496 h_v1545 he_v1546 hinv342 e_v1546 s342 v1496 v1545
                store_step with ih.eo__24str_5fre_5fconsume_5frec s343 v1439 v1495 v1546 _ _ _ hinv343 h64 (hG.rem hrem) h_v1439 h_v1495 h_v1546 as ⟨v1547, s344, hinv344, h_v1547⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 dropping h_v1439 h_v1495 h_v1546 hinv343 s343 v1439 v1495 v1546
                store_step with ih.eo__24str_5fmembership_5fre s344 v1547 _ hinv344 h64 (hG.rem hrem) h_v1547 as ⟨v1548, s345, hinv345, h_v1548⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 h_v1388 dropping h_v1547 hinv344 s344 v1547
                store_step with ih.eo__24re_5funflatten s345 v1388 v1548 _ _ hinv345 h64 (hG.rem hrem) h_v1388 h_v1548 as ⟨v1549, s346, hinv346, h_v1549⟩ growing hG carrying h_v2 h_v1039 h_v1386 h_v1387 dropping h_v1388 h_v1548 hinv345 s345 v1388 v1548
                step as ⟨e_v1550, he_v1550⟩
                store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s346 e_v1550 (by rw [he_v1550]; rfl) h_v1387 h_v1549 hinv346 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v1550, s347, hinv347, h_v1550⟩ growing hG carrying h_v2 h_v1039 h_v1386 dropping h_v1387 h_v1549 he_v1550 hinv346 e_v1550 s346 v1387 v1549
                store_step with Store.apply_mk_rep s347 v1386 v1550 _ _ hinv347 h64 h_v1386 h_v1550 as ⟨v1551, s348, hinv348, h_v1551⟩ growing hG carrying h_v2 h_v1039 dropping h_v1386 h_v1550 hinv347 s347 v1386 v1550
                ite_done hinv348 hG with (eo_ite_false_rep _ hx_1221 h_v1551)
              · ite_branch hbv_1221
                ite_stuck hinv158 hG with hx_1221)
            store_step with h_ite_v1552 as ⟨v1552, s159, hinv159, h_v1552⟩ growing hG carrying h_v2 h_v1039 dropping h_a0 h_ite_v1552 h_v1220 hinv158 s158 v1220
            ite_done hinv159 hG with (eo_ite_false_rep _ hx_1059 h_v1552)
          · ite_branch hbv_1059
            ite_stuck hinv67 hG with hx_1059)
        store_step with h_ite_v1553 as ⟨v1553, s68, hinv68, h_v1553⟩ growing hG carrying h_v2 h_v1039 dropping h_a0 h_ite_v1553 h_v1058 hinv67 s67 v1058
        store_step with ih.eo__24str_5fmembership_5fstr s68 v1553 _ hinv68 h64 (hG.rem hrem) h_v1553 as ⟨v1554, s69, hinv69, h_v1554⟩ growing hG carrying h_v2 h_v1039 dropping h_v1553 hinv68 s68 v1553
        store_step with Store.apply_mk_rep s69 v1039 v1554 _ _ hinv69 h64 h_v1039 h_v1554 as ⟨v1555, s70, hinv70, h_v1555⟩ growing hG carrying h_v2 dropping h_v1039 h_v1554 hinv69 s69 v1039 v1554
        step as ⟨e_v1556, he_v1556⟩
        store_step with CtorSpec.eo_re_2e_2a.construct s70 e_v1556 (by rw [he_v1556]; exact empty_args) hinv70 h64 as ⟨v1556, s71, hinv71, h_v1556⟩ growing hG carrying h_v2 h_v1555 dropping he_v1556 hinv70 e_v1556 s70
        store_step with Store.apply_rep s71 v1556 v2 _ _ hinv71 h64 h_v1556 h_v2 (by ns_tac) (by ns_tac) as ⟨v1557, s72, hinv72, h_v1557⟩ growing hG carrying h_v1555 dropping h_v1556 h_v2 hinv71 s71 v1556 v2
        store_step with Store.apply_mk_rep s72 v1555 v1557 _ _ hinv72 h64 h_v1555 h_v1557 as ⟨v1558, s73, hinv73, h_v1558⟩ growing hG carrying dropping h_v1555 h_v1557 hinv72 s72 v1555 v1557
        req_done hinv73 hG with h_v1558 using hq_v1035)
      store_step with h_req_v1559 as ⟨v1559, s74, hinv74, h_v1559⟩ growing hG carrying dropping h_a0 h_req_v1559 h_v1035 h_v1038 h_v2 hinv47 s47 v1035 v1038 v2
      ite_done hinv74 hG with (eo_ite_false_rep _ hx_520 h_v1559)
    · ite_branch hbv_520
      ite_stuck hinv23 hG with hx_520)
  store_step with h_ite_v1560 as ⟨v1560, s24, hinv24, h_v1560⟩ growing hG carrying dropping h_a0 h_ite_v1560 h_v2 h_v519 hinv23 s23 v2 v519
  case_done hinv24 hG with h_v1560 in EoCases.__str_re_consume.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

end pathos_compiled_checker
