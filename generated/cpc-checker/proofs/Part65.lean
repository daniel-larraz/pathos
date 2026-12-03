module
public import $PROOFS$.Head
public import $PROOFS$.Part64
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

set_option maxHeartbeats 15420000 in
theorem case_1_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping he_v0 e_v0
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s1 e_v1 (by rw [he_v1]; exact empty_args) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping he_v1 hinv1 e_v1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a0 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  store_step with ih.eo__24str_5fflatten s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s4 e_v4 (by rw [he_v4]; rfl) h_v0 h_v3 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 he_v4 hinv4 e_v4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with ih.eo__24re_5fflatten s6 v5 a1 _ _ hinv6 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 hinv6 s6 v5
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo_str_2eto_5fre.construct s7 e_v7 (by rw [he_v7]; exact empty_args) hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping he_v7 hinv7 e_v7 s7
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with ih.eo__24re_5frev_5fmap_5frev s10 v6 v9 _ _ hinv10 h64 (hG.rem hrem) h_v6 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v6 h_v9 hinv10 s10 v6 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s11 e_v11 (by rw [he_v11]; exact empty_args) hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping he_v11 hinv11 e_v11 s11
  step as ⟨e_v12, he_v12⟩
  store_step with CtorSpec.eo_str_2e_2b_2b.construct s12 e_v12 (by rw [he_v12]; exact empty_args) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping he_v12 hinv12 e_v12 s12
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v13 (by rw [he_v13]; rfl) h_v12 h_a0 hinv13 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v12 he_v13 hinv13 e_v13 s13 v12
  store_step with ih.eo__24str_5fflatten s14 v13 _ hinv14 h64 (hG.rem hrem) h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v13 hinv14 s14 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s15 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping h_v11 h_v14 he_v15 hinv15 e_v15 s15 v11 v14
  store_step with ih.eo__24str_5fre_5fconsume_5frec s16 v4 v10 v15 _ _ _ hinv16 h64 (hG.rem hrem) h_v4 h_v10 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v15 h_v4 hinv16 s16 v10 v15 v4
  store_step with Store.literal_boolean_spec s17 false hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v16 dropping hinv17 s17
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_eq s18 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v16 h_v17 he_v18 hinv18 e_v18 s18 v16 v17
  have h_ite_v513 := (show if_175_eo__24str_5fre_5fconsume s19 v18 a0 a1 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_175_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s19
    rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
    · ite_branch hbv_19
      store_step with Store.literal_boolean_spec s19 false hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 dropping h_v18 v18
      ite_done hinv20 hG with (eo_ite_true_rep _ hx_19 h_v19)
    · ite_branch hbv_19
      step as ⟨e_v20, he_v20⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s19 e_v20 (by rw [he_v20]; exact empty_args) hinv19 h64 as ⟨v20, s20, hinv20, h_v20⟩ growing hG carrying h_a0 h_a1 dropping h_v18 he_v20 e_v20 v18
      store_step with Store.literal_boolean_spec s20 false hinv20 h64 as ⟨v21, s21, hinv21, h_v21⟩ growing hG carrying h_a0 h_a1 h_v20 dropping
      step as ⟨e_v22, he_v22⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s21 e_v22 (by rw [he_v22]; exact empty_args) hinv21 h64 as ⟨v22, s22, hinv22, h_v22⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping he_v22 hinv21 e_v22 s21
      step as ⟨e_v23, he_v23⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s22 e_v23 (by rw [he_v23]; exact empty_args) hinv22 h64 as ⟨v23, s23, hinv23, h_v23⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping he_v23 hinv22 e_v23 s22
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v24 (by rw [he_v24]; rfl) h_v23 h_a0 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v24, s24, hinv24, h_v24⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v23 he_v24 hinv23 e_v24 s23 v23
      store_step with ih.eo__24str_5fflatten s24 v24 _ hinv24 h64 (hG.rem hrem) h_v24 as ⟨v25, s25, hinv25, h_v25⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v24 hinv24 s24 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s25 e_v26 (by rw [he_v26]; rfl) h_v22 h_v25 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v26, s26, hinv26, h_v26⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v22 h_v25 he_v26 hinv25 e_v26 s25 v22 v25
      store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v27, s27, hinv27, h_v27⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping hinv26 s26
      store_step with ih.eo__24re_5fflatten s27 v27 a1 _ _ hinv27 h64 (hG.rem hrem) h_v27 h_a1 as ⟨v28, s28, hinv28, h_v28⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v27 hinv27 s27 v27
      step as ⟨e_v29, he_v29⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s28 e_v29 (by rw [he_v29]; exact empty_args) hinv28 h64 as ⟨v29, s29, hinv29, h_v29⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping he_v29 hinv28 e_v29 s28
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s29 _ _ rfl hinv29 h64 as ⟨v30, s30, hinv30, h_v30⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 h_v29 dropping hinv29 s29
      store_step with Store.apply_rep s30 v29 v30 _ _ hinv30 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s31, hinv31, h_v31⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping h_v29 h_v30 hinv30 s30 v29 v30
      store_step with ih.eo__24re_5frev_5fmap_5frev s31 v28 v31 _ _ hinv31 h64 (hG.rem hrem) h_v28 h_v31 as ⟨v32, s32, hinv32, h_v32⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v28 h_v31 hinv31 s31 v28 v31
      step as ⟨e_v33, he_v33⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s32 e_v33 (by rw [he_v33]; exact empty_args) hinv32 h64 as ⟨v33, s33, hinv33, h_v33⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping he_v33 hinv32 e_v33 s32
      step as ⟨e_v34, he_v34⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s33 e_v34 (by rw [he_v34]; exact empty_args) hinv33 h64 as ⟨v34, s34, hinv34, h_v34⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping he_v34 hinv33 e_v34 s33
      step as ⟨e_v35, he_v35⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s34 e_v35 (by rw [he_v35]; rfl) h_v34 h_a0 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v35, s35, hinv35, h_v35⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v34 he_v35 hinv34 e_v35 s34 v34
      store_step with ih.eo__24str_5fflatten s35 v35 _ hinv35 h64 (hG.rem hrem) h_v35 as ⟨v36, s36, hinv36, h_v36⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v35 hinv35 s35 v35
      step as ⟨e_v37, he_v37⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s36 e_v37 (by rw [he_v37]; rfl) h_v33 h_v36 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v37, s37, hinv37, h_v37⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping h_v33 h_v36 he_v37 hinv36 e_v37 s36 v33 v36
      store_step with ih.eo__24str_5fre_5fconsume_5frec s37 v26 v32 v37 _ _ _ hinv37 h64 (hG.rem hrem) h_v26 h_v32 h_v37 as ⟨v38, s38, hinv38, h_v38⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v26 h_v32 h_v37 hinv37 s37 v26 v32 v37
      store_step with ih.eo__24str_5fmembership_5fre s38 v38 _ hinv38 h64 (hG.rem hrem) h_v38 as ⟨v39, s39, hinv39, h_v39⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v38 hinv38 s38 v38
      step as ⟨e_v40, he_v40⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s39 e_v40 (by rw [he_v40]; exact empty_args) hinv39 h64 as ⟨v40, s40, hinv40, h_v40⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping he_v40 hinv39 e_v40 s39
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s40 _ _ rfl hinv40 h64 as ⟨v41, s41, hinv41, h_v41⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 h_v40 dropping hinv40 s40
      store_step with Store.apply_rep s41 v40 v41 _ _ hinv41 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s42, hinv42, h_v42⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping h_v40 h_v41 hinv41 s41 v40 v41
      step as ⟨e_v43, he_v43⟩
      store_step with Store.builtin_spec_eq s42 e_v43 (by rw [he_v43]; rfl) h_v39 h_v42 hinv42 h64 as ⟨v43, s43, hinv43, h_v43⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v39 h_v42 he_v43 hinv42 e_v43 s42 v39 v42
      step as ⟨e_v44, he_v44⟩
      store_step with Store.builtin_spec_not s43 e_v44 (by rw [he_v44]; rfl) h_v43 hinv43 h64 as ⟨v44, s44, hinv44, h_v44⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v43 he_v44 hinv43 e_v44 s43 v43
      step as ⟨e_v45, he_v45⟩
      store_step with Store.builtin_spec_and s44 e_v45 (by rw [he_v45]; rfl) h_v21 h_v44 hinv44 h64 as ⟨v45, s45, hinv45, h_v45⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v21 h_v44 he_v45 hinv44 e_v45 s44 v21 v44
      have h_ite_v69 := (show if_135_eo__24str_5fre_5fconsume s45 v45 a0 a1 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_135_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s45
        rcases Store.boolean_value_term h_v45 with ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩
        · ite_branch hbv_46
          step as ⟨e_v46, he_v46⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v46 (by rw [he_v46]; exact empty_args) hinv45 h64 as ⟨v46, s46, hinv46, h_v46⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 he_v46 e_v46 v45
          step as ⟨e_v47, he_v47⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v47 (by rw [he_v47]; exact empty_args) hinv46 h64 as ⟨v47, s47, hinv47, h_v47⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping he_v47 e_v47
          step as ⟨e_v48, he_v48⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v48 (by rw [he_v48]; rfl) h_v47 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v48, s48, hinv48, h_v48⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v47 he_v48 e_v48 v47
          store_step with ih.eo__24str_5fflatten s48 v48 _ hinv48 h64 (hG.rem hrem) h_v48 as ⟨v49, s49, hinv49, h_v49⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v48 v48
          step as ⟨e_v50, he_v50⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v50 (by rw [he_v50]; rfl) h_v46 h_v49 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v50, s50, hinv50, h_v50⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v46 h_v49 he_v50 e_v50 v46 v49
          ite_done hinv50 hG with (eo_ite_true_rep _ hx_46 h_v50)
        · ite_branch hbv_46
          step as ⟨e_v51, he_v51⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s45 e_v51 (by rw [he_v51]; exact empty_args) hinv45 h64 as ⟨v51, s46, hinv46, h_v51⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 he_v51 e_v51 v45
          step as ⟨e_v52, he_v52⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s46 e_v52 (by rw [he_v52]; exact empty_args) hinv46 h64 as ⟨v52, s47, hinv47, h_v52⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping he_v52 e_v52
          step as ⟨e_v53, he_v53⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v53 (by rw [he_v53]; rfl) h_v52 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v53, s48, hinv48, h_v53⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v52 he_v53 e_v53 v52
          store_step with ih.eo__24str_5fflatten s48 v53 _ hinv48 h64 (hG.rem hrem) h_v53 as ⟨v54, s49, hinv49, h_v54⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v53 v53
          step as ⟨e_v55, he_v55⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v55 (by rw [he_v55]; rfl) h_v51 h_v54 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s50, hinv50, h_v55⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v51 h_v54 he_v55 e_v55 v51 v54
          store_step with Store.literal_boolean_spec s50 true hinv50 h64 as ⟨v56, s51, hinv51, h_v56⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping
          store_step with ih.eo__24re_5fflatten s51 v56 a1 _ _ hinv51 h64 (hG.rem hrem) h_v56 h_a1 as ⟨v57, s52, hinv52, h_v57⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v56 v56
          step as ⟨e_v58, he_v58⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s52 e_v58 (by rw [he_v58]; exact empty_args) hinv52 h64 as ⟨v58, s53, hinv53, h_v58⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping he_v58 e_v58
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s53 _ _ rfl hinv53 h64 as ⟨v59, s54, hinv54, h_v59⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 h_v58 dropping
          store_step with Store.apply_rep s54 v58 v59 _ _ hinv54 h64 h_v58 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s55, hinv55, h_v60⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping h_v58 h_v59 v58 v59
          store_step with ih.eo__24re_5frev_5fmap_5frev s55 v57 v60 _ _ hinv55 h64 (hG.rem hrem) h_v57 h_v60 as ⟨v61, s56, hinv56, h_v61⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v57 h_v60 v57 v60
          step as ⟨e_v62, he_v62⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s56 e_v62 (by rw [he_v62]; exact empty_args) hinv56 h64 as ⟨v62, s57, hinv57, h_v62⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping he_v62 e_v62
          step as ⟨e_v63, he_v63⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s57 e_v63 (by rw [he_v63]; exact empty_args) hinv57 h64 as ⟨v63, s58, hinv58, h_v63⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping he_v63 e_v63
          step as ⟨e_v64, he_v64⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v64 (by rw [he_v64]; rfl) h_v63 h_a0 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v64, s59, hinv59, h_v64⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v63 he_v64 e_v64 v63
          store_step with ih.eo__24str_5fflatten s59 v64 _ hinv59 h64 (hG.rem hrem) h_v64 as ⟨v65, s60, hinv60, h_v65⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v64 v64
          step as ⟨e_v66, he_v66⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v66 (by rw [he_v66]; rfl) h_v62 h_v65 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v66, s61, hinv61, h_v66⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping h_v62 h_v65 he_v66 e_v66 v62 v65
          store_step with ih.eo__24str_5fre_5fconsume_5frec s61 v55 v61 v66 _ _ _ hinv61 h64 (hG.rem hrem) h_v55 h_v61 h_v66 as ⟨v67, s62, hinv62, h_v67⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v55 h_v61 h_v66 v55 v61 v66
          store_step with ih.eo__24str_5fmembership_5fstr s62 v67 _ hinv62 h64 (hG.rem hrem) h_v67 as ⟨v68, s63, hinv63, h_v68⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v67 v67
          ite_done hinv63 hG with (eo_ite_false_rep _ hx_46 h_v68)
        · ite_branch hbv_46
          ite_stuck hinv45 hG with hx_46)
      store_step with h_ite_v69 as ⟨v69, s46, hinv46, h_v69⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_ite_v69 h_v45 hinv45 s45 v45
      step as ⟨e_v70, he_v70⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v70 (by rw [he_v70]; rfl) h_v20 h_v69 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v70, s47, hinv47, h_v70⟩ growing hG carrying h_a0 h_a1 dropping h_v20 h_v69 he_v70 hinv46 e_v70 s46 v20 v69
      store_step with Store.literal_boolean_spec s47 true hinv47 h64 as ⟨v71, s48, hinv48, h_v71⟩ growing hG carrying h_a0 h_a1 h_v70 dropping hinv47 s47
      store_step with Store.literal_boolean_spec s48 false hinv48 h64 as ⟨v72, s49, hinv49, h_v72⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping hinv48 s48
      step as ⟨e_v73, he_v73⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s49 e_v73 (by rw [he_v73]; exact empty_args) hinv49 h64 as ⟨v73, s50, hinv50, h_v73⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping he_v73 hinv49 e_v73 s49
      step as ⟨e_v74, he_v74⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s50 e_v74 (by rw [he_v74]; exact empty_args) hinv50 h64 as ⟨v74, s51, hinv51, h_v74⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping he_v74 hinv50 e_v74 s50
      step as ⟨e_v75, he_v75⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v75 (by rw [he_v75]; rfl) h_v74 h_a0 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v75, s52, hinv52, h_v75⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v74 he_v75 hinv51 e_v75 s51 v74
      store_step with ih.eo__24str_5fflatten s52 v75 _ hinv52 h64 (hG.rem hrem) h_v75 as ⟨v76, s53, hinv53, h_v76⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v75 hinv52 s52 v75
      step as ⟨e_v77, he_v77⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v77 (by rw [he_v77]; rfl) h_v73 h_v76 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v77, s54, hinv54, h_v77⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v73 h_v76 he_v77 hinv53 e_v77 s53 v73 v76
      store_step with Store.literal_boolean_spec s54 true hinv54 h64 as ⟨v78, s55, hinv55, h_v78⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping hinv54 s54
      store_step with ih.eo__24re_5fflatten s55 v78 a1 _ _ hinv55 h64 (hG.rem hrem) h_v78 h_a1 as ⟨v79, s56, hinv56, h_v79⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v78 hinv55 s55 v78
      step as ⟨e_v80, he_v80⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s56 e_v80 (by rw [he_v80]; exact empty_args) hinv56 h64 as ⟨v80, s57, hinv57, h_v80⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping he_v80 hinv56 e_v80 s56
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s57 _ _ rfl hinv57 h64 as ⟨v81, s58, hinv58, h_v81⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 h_v80 dropping hinv57 s57
      store_step with Store.apply_rep s58 v80 v81 _ _ hinv58 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s59, hinv59, h_v82⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping h_v80 h_v81 hinv58 s58 v80 v81
      store_step with ih.eo__24re_5frev_5fmap_5frev s59 v79 v82 _ _ hinv59 h64 (hG.rem hrem) h_v79 h_v82 as ⟨v83, s60, hinv60, h_v83⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v79 h_v82 hinv59 s59 v79 v82
      step as ⟨e_v84, he_v84⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s60 e_v84 (by rw [he_v84]; exact empty_args) hinv60 h64 as ⟨v84, s61, hinv61, h_v84⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping he_v84 hinv60 e_v84 s60
      step as ⟨e_v85, he_v85⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s61 e_v85 (by rw [he_v85]; exact empty_args) hinv61 h64 as ⟨v85, s62, hinv62, h_v85⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping he_v85 hinv61 e_v85 s61
      step as ⟨e_v86, he_v86⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s62 e_v86 (by rw [he_v86]; rfl) h_v85 h_a0 hinv62 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v86, s63, hinv63, h_v86⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v85 he_v86 hinv62 e_v86 s62 v85
      store_step with ih.eo__24str_5fflatten s63 v86 _ hinv63 h64 (hG.rem hrem) h_v86 as ⟨v87, s64, hinv64, h_v87⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v86 hinv63 s63 v86
      step as ⟨e_v88, he_v88⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s64 e_v88 (by rw [he_v88]; rfl) h_v84 h_v87 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v88, s65, hinv65, h_v88⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping h_v84 h_v87 he_v88 hinv64 e_v88 s64 v84 v87
      store_step with ih.eo__24str_5fre_5fconsume_5frec s65 v77 v83 v88 _ _ _ hinv65 h64 (hG.rem hrem) h_v77 h_v83 h_v88 as ⟨v89, s66, hinv66, h_v89⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v77 h_v83 h_v88 hinv65 s65 v77 v83 v88
      store_step with ih.eo__24str_5fmembership_5fre s66 v89 _ hinv66 h64 (hG.rem hrem) h_v89 as ⟨v90, s67, hinv67, h_v90⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v89 hinv66 s66 v89
      step as ⟨e_v91, he_v91⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s67 e_v91 (by rw [he_v91]; exact empty_args) hinv67 h64 as ⟨v91, s68, hinv68, h_v91⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping he_v91 hinv67 e_v91 s67
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s68 _ _ rfl hinv68 h64 as ⟨v92, s69, hinv69, h_v92⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 h_v91 dropping hinv68 s68
      store_step with Store.apply_rep s69 v91 v92 _ _ hinv69 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s70, hinv70, h_v93⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping h_v91 h_v92 hinv69 s69 v91 v92
      step as ⟨e_v94, he_v94⟩
      store_step with Store.builtin_spec_eq s70 e_v94 (by rw [he_v94]; rfl) h_v90 h_v93 hinv70 h64 as ⟨v94, s71, hinv71, h_v94⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v90 h_v93 he_v94 hinv70 e_v94 s70 v90 v93
      step as ⟨e_v95, he_v95⟩
      store_step with Store.builtin_spec_not s71 e_v95 (by rw [he_v95]; rfl) h_v94 hinv71 h64 as ⟨v95, s72, hinv72, h_v95⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v94 he_v95 hinv71 e_v95 s71 v94
      step as ⟨e_v96, he_v96⟩
      store_step with Store.builtin_spec_and s72 e_v96 (by rw [he_v96]; rfl) h_v72 h_v95 hinv72 h64 as ⟨v96, s73, hinv73, h_v96⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v72 h_v95 he_v96 hinv72 e_v96 s72 v72 v95
      have h_ite_v121 := (show if_137_eo__24str_5fre_5fconsume s73 v96 a1 a0 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_137_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s73
        rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
        · ite_branch hbv_97
          store_step with Store.literal_boolean_spec s73 true hinv73 h64 as ⟨v97, s74, hinv74, h_v97⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v96 v96
          store_step with ih.eo__24re_5fflatten s74 v97 a1 _ _ hinv74 h64 (hG.rem hrem) h_v97 h_a1 as ⟨v98, s75, hinv75, h_v98⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v97 v97
          step as ⟨e_v99, he_v99⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s75 e_v99 (by rw [he_v99]; exact empty_args) hinv75 h64 as ⟨v99, s76, hinv76, h_v99⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 dropping he_v99 e_v99
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v100, s77, hinv77, h_v100⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 h_v99 dropping
          store_step with Store.apply_rep s77 v99 v100 _ _ hinv77 h64 h_v99 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s78, hinv78, h_v101⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v98 dropping h_v100 h_v99 v100 v99
          store_step with ih.eo__24re_5frev_5fmap_5frev s78 v98 v101 _ _ hinv78 h64 (hG.rem hrem) h_v98 h_v101 as ⟨v102, s79, hinv79, h_v102⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v101 h_v98 v101 v98
          ite_done hinv79 hG with (eo_ite_true_rep _ hx_97 h_v102)
        · ite_branch hbv_97
          step as ⟨e_v103, he_v103⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s73 e_v103 (by rw [he_v103]; exact empty_args) hinv73 h64 as ⟨v103, s74, hinv74, h_v103⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v96 he_v103 e_v103 v96
          step as ⟨e_v104, he_v104⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s74 e_v104 (by rw [he_v104]; exact empty_args) hinv74 h64 as ⟨v104, s75, hinv75, h_v104⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping he_v104 e_v104
          step as ⟨e_v105, he_v105⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v105 (by rw [he_v105]; rfl) h_v104 h_a0 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v105, s76, hinv76, h_v105⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping h_v104 he_v105 e_v105 v104
          store_step with ih.eo__24str_5fflatten s76 v105 _ hinv76 h64 (hG.rem hrem) h_v105 as ⟨v106, s77, hinv77, h_v106⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v103 dropping h_v105 v105
          step as ⟨e_v107, he_v107⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v107 (by rw [he_v107]; rfl) h_v103 h_v106 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v107, s78, hinv78, h_v107⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v103 h_v106 he_v107 e_v107 v103 v106
          store_step with Store.literal_boolean_spec s78 true hinv78 h64 as ⟨v108, s79, hinv79, h_v108⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping
          store_step with ih.eo__24re_5fflatten s79 v108 a1 _ _ hinv79 h64 (hG.rem hrem) h_v108 h_a1 as ⟨v109, s80, hinv80, h_v109⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping h_v108 v108
          step as ⟨e_v110, he_v110⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s80 e_v110 (by rw [he_v110]; exact empty_args) hinv80 h64 as ⟨v110, s81, hinv81, h_v110⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 dropping he_v110 e_v110
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s81 _ _ rfl hinv81 h64 as ⟨v111, s82, hinv82, h_v111⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 h_v110 dropping
          store_step with Store.apply_rep s82 v110 v111 _ _ hinv82 h64 h_v110 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s83, hinv83, h_v112⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v109 dropping h_v110 h_v111 v110 v111
          store_step with ih.eo__24re_5frev_5fmap_5frev s83 v109 v112 _ _ hinv83 h64 (hG.rem hrem) h_v109 h_v112 as ⟨v113, s84, hinv84, h_v113⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 dropping h_v109 h_v112 v109 v112
          step as ⟨e_v114, he_v114⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s84 e_v114 (by rw [he_v114]; exact empty_args) hinv84 h64 as ⟨v114, s85, hinv85, h_v114⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 dropping he_v114 e_v114
          step as ⟨e_v115, he_v115⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s85 e_v115 (by rw [he_v115]; exact empty_args) hinv85 h64 as ⟨v115, s86, hinv86, h_v115⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping he_v115 e_v115
          step as ⟨e_v116, he_v116⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v116 (by rw [he_v116]; rfl) h_v115 h_a0 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v116, s87, hinv87, h_v116⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping h_v115 he_v116 e_v116 v115
          store_step with ih.eo__24str_5fflatten s87 v116 _ hinv87 h64 (hG.rem hrem) h_v116 as ⟨v117, s88, hinv88, h_v117⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 h_v114 dropping h_v116 v116
          step as ⟨e_v118, he_v118⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v118 (by rw [he_v118]; rfl) h_v114 h_v117 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v118, s89, hinv89, h_v118⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v107 h_v113 dropping h_v114 h_v117 he_v118 e_v118 v114 v117
          store_step with ih.eo__24str_5fre_5fconsume_5frec s89 v107 v113 v118 _ _ _ hinv89 h64 (hG.rem hrem) h_v107 h_v113 h_v118 as ⟨v119, s90, hinv90, h_v119⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v107 h_v113 h_v118 v107 v113 v118
          store_step with ih.eo__24str_5fmembership_5fre s90 v119 _ hinv90 h64 (hG.rem hrem) h_v119 as ⟨v120, s91, hinv91, h_v120⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v119 v119
          ite_done hinv91 hG with (eo_ite_false_rep _ hx_97 h_v120)
        · ite_branch hbv_97
          ite_stuck hinv73 hG with hx_97)
      store_step with h_ite_v121 as ⟨v121, s74, hinv74, h_v121⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_ite_v121 h_v96 hinv73 s73 v96
      store_step with ih.eo__24re_5fflatten s74 v71 v121 _ _ hinv74 h64 (hG.rem hrem) h_v71 h_v121 as ⟨v122, s75, hinv75, h_v122⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v121 h_v71 hinv74 s74 v121 v71
      step as ⟨e_v123, he_v123⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s75 e_v123 (by rw [he_v123]; exact empty_args) hinv75 h64 as ⟨v123, s76, hinv76, h_v123⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping he_v123 hinv75 e_v123 s75
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v124, s77, hinv77, h_v124⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 h_v123 dropping hinv76 s76
      store_step with Store.apply_rep s77 v123 v124 _ _ hinv77 h64 h_v123 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s78, hinv78, h_v125⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping h_v123 h_v124 hinv77 s77 v123 v124
      store_step with ih.eo__24re_5frev_5fmap_5frev s78 v122 v125 _ _ hinv78 h64 (hG.rem hrem) h_v122 h_v125 as ⟨v126, s79, hinv79, h_v126⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v122 h_v125 hinv78 s78 v122 v125
      step as ⟨e_v127, he_v127⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s79 e_v127 (by rw [he_v127]; exact empty_args) hinv79 h64 as ⟨v127, s80, hinv80, h_v127⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping he_v127 hinv79 e_v127 s79
      store_step with Store.literal_boolean_spec s80 false hinv80 h64 as ⟨v128, s81, hinv81, h_v128⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping hinv80 s80
      step as ⟨e_v129, he_v129⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s81 e_v129 (by rw [he_v129]; exact empty_args) hinv81 h64 as ⟨v129, s82, hinv82, h_v129⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping he_v129 hinv81 e_v129 s81
      step as ⟨e_v130, he_v130⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s82 e_v130 (by rw [he_v130]; exact empty_args) hinv82 h64 as ⟨v130, s83, hinv83, h_v130⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping he_v130 hinv82 e_v130 s82
      step as ⟨e_v131, he_v131⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v131 (by rw [he_v131]; rfl) h_v130 h_a0 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v131, s84, hinv84, h_v131⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v130 he_v131 hinv83 e_v131 s83 v130
      store_step with ih.eo__24str_5fflatten s84 v131 _ hinv84 h64 (hG.rem hrem) h_v131 as ⟨v132, s85, hinv85, h_v132⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v131 hinv84 s84 v131
      step as ⟨e_v133, he_v133⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s85 e_v133 (by rw [he_v133]; rfl) h_v129 h_v132 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v133, s86, hinv86, h_v133⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v129 h_v132 he_v133 hinv85 e_v133 s85 v129 v132
      store_step with Store.literal_boolean_spec s86 true hinv86 h64 as ⟨v134, s87, hinv87, h_v134⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping hinv86 s86
      store_step with ih.eo__24re_5fflatten s87 v134 a1 _ _ hinv87 h64 (hG.rem hrem) h_v134 h_a1 as ⟨v135, s88, hinv88, h_v135⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v134 hinv87 s87 v134
      step as ⟨e_v136, he_v136⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s88 e_v136 (by rw [he_v136]; exact empty_args) hinv88 h64 as ⟨v136, s89, hinv89, h_v136⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping he_v136 hinv88 e_v136 s88
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s89 _ _ rfl hinv89 h64 as ⟨v137, s90, hinv90, h_v137⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 h_v136 dropping hinv89 s89
      store_step with Store.apply_rep s90 v136 v137 _ _ hinv90 h64 h_v136 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s91, hinv91, h_v138⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping h_v136 h_v137 hinv90 s90 v136 v137
      store_step with ih.eo__24re_5frev_5fmap_5frev s91 v135 v138 _ _ hinv91 h64 (hG.rem hrem) h_v135 h_v138 as ⟨v139, s92, hinv92, h_v139⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v135 h_v138 hinv91 s91 v135 v138
      step as ⟨e_v140, he_v140⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s92 e_v140 (by rw [he_v140]; exact empty_args) hinv92 h64 as ⟨v140, s93, hinv93, h_v140⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping he_v140 hinv92 e_v140 s92
      step as ⟨e_v141, he_v141⟩
      store_step with CtorSpec.eo_str_2e_2b_2b.construct s93 e_v141 (by rw [he_v141]; exact empty_args) hinv93 h64 as ⟨v141, s94, hinv94, h_v141⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping he_v141 hinv93 e_v141 s93
      step as ⟨e_v142, he_v142⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s94 e_v142 (by rw [he_v142]; rfl) h_v141 h_a0 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v142, s95, hinv95, h_v142⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v141 he_v142 hinv94 e_v142 s94 v141
      store_step with ih.eo__24str_5fflatten s95 v142 _ hinv95 h64 (hG.rem hrem) h_v142 as ⟨v143, s96, hinv96, h_v143⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v142 hinv95 s95 v142
      step as ⟨e_v144, he_v144⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s96 e_v144 (by rw [he_v144]; rfl) h_v140 h_v143 hinv96 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v144, s97, hinv97, h_v144⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping h_v140 h_v143 he_v144 hinv96 e_v144 s96 v140 v143
      store_step with ih.eo__24str_5fre_5fconsume_5frec s97 v133 v139 v144 _ _ _ hinv97 h64 (hG.rem hrem) h_v133 h_v139 h_v144 as ⟨v145, s98, hinv98, h_v145⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v133 h_v139 h_v144 hinv97 s97 v133 v139 v144
      store_step with ih.eo__24str_5fmembership_5fre s98 v145 _ hinv98 h64 (hG.rem hrem) h_v145 as ⟨v146, s99, hinv99, h_v146⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v145 hinv98 s98 v145
      step as ⟨e_v147, he_v147⟩
      store_step with CtorSpec.eo_str_2eto_5fre.construct s99 e_v147 (by rw [he_v147]; exact empty_args) hinv99 h64 as ⟨v147, s100, hinv100, h_v147⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping he_v147 hinv99 e_v147 s99
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s100 _ _ rfl hinv100 h64 as ⟨v148, s101, hinv101, h_v148⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 h_v147 dropping hinv100 s100
      store_step with Store.apply_rep s101 v147 v148 _ _ hinv101 h64 h_v147 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s102, hinv102, h_v149⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping h_v147 h_v148 hinv101 s101 v147 v148
      step as ⟨e_v150, he_v150⟩
      store_step with Store.builtin_spec_eq s102 e_v150 (by rw [he_v150]; rfl) h_v146 h_v149 hinv102 h64 as ⟨v150, s103, hinv103, h_v150⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v146 h_v149 he_v150 hinv102 e_v150 s102 v146 v149
      step as ⟨e_v151, he_v151⟩
      store_step with Store.builtin_spec_not s103 e_v151 (by rw [he_v151]; rfl) h_v150 hinv103 h64 as ⟨v151, s104, hinv104, h_v151⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v150 he_v151 hinv103 e_v151 s103 v150
      step as ⟨e_v152, he_v152⟩
      store_step with Store.builtin_spec_and s104 e_v152 (by rw [he_v152]; rfl) h_v128 h_v151 hinv104 h64 as ⟨v152, s105, hinv105, h_v152⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v128 h_v151 he_v152 hinv104 e_v152 s104 v128 v151
      have h_ite_v176 := (show if_139_eo__24str_5fre_5fconsume s105 v152 a0 a1 ⦃ r s' => s'.Inv ∧ s105.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_139_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s105
        rcases Store.boolean_value_term h_v152 with ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩
        · ite_branch hbv_153
          step as ⟨e_v153, he_v153⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s105 e_v153 (by rw [he_v153]; exact empty_args) hinv105 h64 as ⟨v153, s106, hinv106, h_v153⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 he_v153 e_v153 v152
          step as ⟨e_v154, he_v154⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s106 e_v154 (by rw [he_v154]; exact empty_args) hinv106 h64 as ⟨v154, s107, hinv107, h_v154⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping he_v154 e_v154
          step as ⟨e_v155, he_v155⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v155 (by rw [he_v155]; rfl) h_v154 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v155, s108, hinv108, h_v155⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v154 he_v155 e_v155 v154
          store_step with ih.eo__24str_5fflatten s108 v155 _ hinv108 h64 (hG.rem hrem) h_v155 as ⟨v156, s109, hinv109, h_v156⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v155 v155
          step as ⟨e_v157, he_v157⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v157 (by rw [he_v157]; rfl) h_v153 h_v156 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v157, s110, hinv110, h_v157⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v153 h_v156 he_v157 e_v157 v153 v156
          ite_done hinv110 hG with (eo_ite_true_rep _ hx_153 h_v157)
        · ite_branch hbv_153
          step as ⟨e_v158, he_v158⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s105 e_v158 (by rw [he_v158]; exact empty_args) hinv105 h64 as ⟨v158, s106, hinv106, h_v158⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 he_v158 e_v158 v152
          step as ⟨e_v159, he_v159⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s106 e_v159 (by rw [he_v159]; exact empty_args) hinv106 h64 as ⟨v159, s107, hinv107, h_v159⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping he_v159 e_v159
          step as ⟨e_v160, he_v160⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v160 (by rw [he_v160]; rfl) h_v159 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s108, hinv108, h_v160⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v159 he_v160 e_v160 v159
          store_step with ih.eo__24str_5fflatten s108 v160 _ hinv108 h64 (hG.rem hrem) h_v160 as ⟨v161, s109, hinv109, h_v161⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v160 v160
          step as ⟨e_v162, he_v162⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v162 (by rw [he_v162]; rfl) h_v158 h_v161 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v162, s110, hinv110, h_v162⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v158 h_v161 he_v162 e_v162 v158 v161
          store_step with Store.literal_boolean_spec s110 true hinv110 h64 as ⟨v163, s111, hinv111, h_v163⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping
          store_step with ih.eo__24re_5fflatten s111 v163 a1 _ _ hinv111 h64 (hG.rem hrem) h_v163 h_a1 as ⟨v164, s112, hinv112, h_v164⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v163 v163
          step as ⟨e_v165, he_v165⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s112 e_v165 (by rw [he_v165]; exact empty_args) hinv112 h64 as ⟨v165, s113, hinv113, h_v165⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping he_v165 e_v165
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s113 _ _ rfl hinv113 h64 as ⟨v166, s114, hinv114, h_v166⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 h_v165 dropping
          store_step with Store.apply_rep s114 v165 v166 _ _ hinv114 h64 h_v165 h_v166 (by ns_tac) (by ns_tac) as ⟨v167, s115, hinv115, h_v167⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping h_v165 h_v166 v165 v166
          store_step with ih.eo__24re_5frev_5fmap_5frev s115 v164 v167 _ _ hinv115 h64 (hG.rem hrem) h_v164 h_v167 as ⟨v168, s116, hinv116, h_v168⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v164 h_v167 v164 v167
          step as ⟨e_v169, he_v169⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s116 e_v169 (by rw [he_v169]; exact empty_args) hinv116 h64 as ⟨v169, s117, hinv117, h_v169⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping he_v169 e_v169
          step as ⟨e_v170, he_v170⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s117 e_v170 (by rw [he_v170]; exact empty_args) hinv117 h64 as ⟨v170, s118, hinv118, h_v170⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping he_v170 e_v170
          step as ⟨e_v171, he_v171⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v171 (by rw [he_v171]; rfl) h_v170 h_a0 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v171, s119, hinv119, h_v171⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v170 he_v171 e_v171 v170
          store_step with ih.eo__24str_5fflatten s119 v171 _ hinv119 h64 (hG.rem hrem) h_v171 as ⟨v172, s120, hinv120, h_v172⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v171 v171
          step as ⟨e_v173, he_v173⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v173 (by rw [he_v173]; rfl) h_v169 h_v172 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v173, s121, hinv121, h_v173⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping h_v169 h_v172 he_v173 e_v173 v169 v172
          store_step with ih.eo__24str_5fre_5fconsume_5frec s121 v162 v168 v173 _ _ _ hinv121 h64 (hG.rem hrem) h_v162 h_v168 h_v173 as ⟨v174, s122, hinv122, h_v174⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v162 h_v168 h_v173 v162 v168 v173
          store_step with ih.eo__24str_5fmembership_5fstr s122 v174 _ hinv122 h64 (hG.rem hrem) h_v174 as ⟨v175, s123, hinv123, h_v175⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v174 v174
          ite_done hinv123 hG with (eo_ite_false_rep _ hx_153 h_v175)
        · ite_branch hbv_153
          ite_stuck hinv105 hG with hx_153)
      store_step with h_ite_v176 as ⟨v176, s106, hinv106, h_v176⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_ite_v176 h_v152 hinv105 s105 v152
      step as ⟨e_v177, he_v177⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s106 e_v177 (by rw [he_v177]; rfl) h_v127 h_v176 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s107, hinv107, h_v177⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping h_v127 h_v176 he_v177 hinv106 e_v177 s106 v127 v176
      store_step with ih.eo__24str_5fre_5fconsume_5frec s107 v70 v126 v177 _ _ _ hinv107 h64 (hG.rem hrem) h_v70 h_v126 h_v177 as ⟨v178, s108, hinv108, h_v178⟩ growing hG carrying h_a0 h_a1 dropping h_v126 h_v177 h_v70 hinv107 s107 v126 v177 v70
      store_step with Store.literal_boolean_spec s108 false hinv108 h64 as ⟨v179, s109, hinv109, h_v179⟩ growing hG carrying h_a0 h_a1 h_v178 dropping hinv108 s108
      step as ⟨e_v180, he_v180⟩
      store_step with Store.builtin_spec_eq s109 e_v180 (by rw [he_v180]; rfl) h_v178 h_v179 hinv109 h64 as ⟨v180, s110, hinv110, h_v180⟩ growing hG carrying h_a0 h_a1 dropping h_v178 h_v179 he_v180 hinv109 e_v180 s109 v178 v179
      have h_ite_v512 := (show if_167_eo__24str_5fre_5fconsume s110 v180 a0 a1 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_167_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s110
        rcases Store.boolean_value_term h_v180 with ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩
        · ite_branch hbv_181
          store_step with Store.literal_boolean_spec s110 false hinv110 h64 as ⟨v181, s111, hinv111, h_v181⟩ growing hG carrying h_a0 h_a1 dropping h_v180 v180
          ite_done hinv111 hG with (eo_ite_true_rep _ hx_181 h_v181)
        · ite_branch hbv_181
          step as ⟨e_v182, he_v182⟩
          store_step with CtorSpec.eo_str_2ein_5fre.construct s110 e_v182 (by rw [he_v182]; exact empty_args) hinv110 h64 as ⟨v182, s111, hinv111, h_v182⟩ growing hG carrying h_a0 h_a1 dropping h_v180 he_v182 e_v182 v180
          step as ⟨e_v183, he_v183⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s111 e_v183 (by rw [he_v183]; exact empty_args) hinv111 h64 as ⟨v183, s112, hinv112, h_v183⟩ growing hG carrying h_a0 h_a1 h_v182 dropping he_v183 e_v183
          step as ⟨e_v184, he_v184⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s112 e_v184 (by rw [he_v184]; exact empty_args) hinv112 h64 as ⟨v184, s113, hinv113, h_v184⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping he_v184 hinv112 e_v184 s112
          store_step with Store.literal_boolean_spec s113 false hinv113 h64 as ⟨v185, s114, hinv114, h_v185⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping hinv113 s113
          step as ⟨e_v186, he_v186⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s114 e_v186 (by rw [he_v186]; exact empty_args) hinv114 h64 as ⟨v186, s115, hinv115, h_v186⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping he_v186 hinv114 e_v186 s114
          step as ⟨e_v187, he_v187⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s115 e_v187 (by rw [he_v187]; exact empty_args) hinv115 h64 as ⟨v187, s116, hinv116, h_v187⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping he_v187 hinv115 e_v187 s115
          step as ⟨e_v188, he_v188⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v188 (by rw [he_v188]; rfl) h_v187 h_a0 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v188, s117, hinv117, h_v188⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v187 he_v188 hinv116 e_v188 s116 v187
          store_step with ih.eo__24str_5fflatten s117 v188 _ hinv117 h64 (hG.rem hrem) h_v188 as ⟨v189, s118, hinv118, h_v189⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v188 hinv117 s117 v188
          step as ⟨e_v190, he_v190⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v190 (by rw [he_v190]; rfl) h_v186 h_v189 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s119, hinv119, h_v190⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v186 h_v189 he_v190 hinv118 e_v190 s118 v186 v189
          store_step with Store.literal_boolean_spec s119 true hinv119 h64 as ⟨v191, s120, hinv120, h_v191⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping hinv119 s119
          store_step with ih.eo__24re_5fflatten s120 v191 a1 _ _ hinv120 h64 (hG.rem hrem) h_v191 h_a1 as ⟨v192, s121, hinv121, h_v192⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v191 hinv120 s120 v191
          step as ⟨e_v193, he_v193⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s121 e_v193 (by rw [he_v193]; exact empty_args) hinv121 h64 as ⟨v193, s122, hinv122, h_v193⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping he_v193 hinv121 e_v193 s121
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s122 _ _ rfl hinv122 h64 as ⟨v194, s123, hinv123, h_v194⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 h_v193 dropping hinv122 s122
          store_step with Store.apply_rep s123 v193 v194 _ _ hinv123 h64 h_v193 h_v194 (by ns_tac) (by ns_tac) as ⟨v195, s124, hinv124, h_v195⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping h_v193 h_v194 hinv123 s123 v193 v194
          store_step with ih.eo__24re_5frev_5fmap_5frev s124 v192 v195 _ _ hinv124 h64 (hG.rem hrem) h_v192 h_v195 as ⟨v196, s125, hinv125, h_v196⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v192 h_v195 hinv124 s124 v192 v195
          step as ⟨e_v197, he_v197⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s125 e_v197 (by rw [he_v197]; exact empty_args) hinv125 h64 as ⟨v197, s126, hinv126, h_v197⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping he_v197 hinv125 e_v197 s125
          step as ⟨e_v198, he_v198⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s126 e_v198 (by rw [he_v198]; exact empty_args) hinv126 h64 as ⟨v198, s127, hinv127, h_v198⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping he_v198 hinv126 e_v198 s126
          step as ⟨e_v199, he_v199⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s127 e_v199 (by rw [he_v199]; rfl) h_v198 h_a0 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v199, s128, hinv128, h_v199⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v198 he_v199 hinv127 e_v199 s127 v198
          store_step with ih.eo__24str_5fflatten s128 v199 _ hinv128 h64 (hG.rem hrem) h_v199 as ⟨v200, s129, hinv129, h_v200⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v199 hinv128 s128 v199
          step as ⟨e_v201, he_v201⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s129 e_v201 (by rw [he_v201]; rfl) h_v197 h_v200 hinv129 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v201, s130, hinv130, h_v201⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping h_v197 h_v200 he_v201 hinv129 e_v201 s129 v197 v200
          store_step with ih.eo__24str_5fre_5fconsume_5frec s130 v190 v196 v201 _ _ _ hinv130 h64 (hG.rem hrem) h_v190 h_v196 h_v201 as ⟨v202, s131, hinv131, h_v202⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v190 h_v196 h_v201 hinv130 s130 v190 v196 v201
          store_step with ih.eo__24str_5fmembership_5fre s131 v202 _ hinv131 h64 (hG.rem hrem) h_v202 as ⟨v203, s132, hinv132, h_v203⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v202 hinv131 s131 v202
          step as ⟨e_v204, he_v204⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s132 e_v204 (by rw [he_v204]; exact empty_args) hinv132 h64 as ⟨v204, s133, hinv133, h_v204⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping he_v204 hinv132 e_v204 s132
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s133 _ _ rfl hinv133 h64 as ⟨v205, s134, hinv134, h_v205⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 h_v204 dropping hinv133 s133
          store_step with Store.apply_rep s134 v204 v205 _ _ hinv134 h64 h_v204 h_v205 (by ns_tac) (by ns_tac) as ⟨v206, s135, hinv135, h_v206⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping h_v204 h_v205 hinv134 s134 v204 v205
          step as ⟨e_v207, he_v207⟩
          store_step with Store.builtin_spec_eq s135 e_v207 (by rw [he_v207]; rfl) h_v203 h_v206 hinv135 h64 as ⟨v207, s136, hinv136, h_v207⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v203 h_v206 he_v207 hinv135 e_v207 s135 v203 v206
          step as ⟨e_v208, he_v208⟩
          store_step with Store.builtin_spec_not s136 e_v208 (by rw [he_v208]; rfl) h_v207 hinv136 h64 as ⟨v208, s137, hinv137, h_v208⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v207 he_v208 hinv136 e_v208 s136 v207
          step as ⟨e_v209, he_v209⟩
          store_step with Store.builtin_spec_and s137 e_v209 (by rw [he_v209]; rfl) h_v185 h_v208 hinv137 h64 as ⟨v209, s138, hinv138, h_v209⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v185 h_v208 he_v209 hinv137 e_v209 s137 v185 v208
          have h_ite_v233 := (show if_141_eo__24str_5fre_5fconsume s138 v209 a0 a1 ⦃ r s' => s'.Inv ∧ s138.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_141_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s138
            rcases Store.boolean_value_term h_v209 with ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩
            · ite_branch hbv_210
              step as ⟨e_v210, he_v210⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s138 e_v210 (by rw [he_v210]; exact empty_args) hinv138 h64 as ⟨v210, s139, hinv139, h_v210⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v209 he_v210 e_v210 v209
              step as ⟨e_v211, he_v211⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s139 e_v211 (by rw [he_v211]; exact empty_args) hinv139 h64 as ⟨v211, s140, hinv140, h_v211⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping he_v211 e_v211
              step as ⟨e_v212, he_v212⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v212 (by rw [he_v212]; rfl) h_v211 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v212, s141, hinv141, h_v212⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping h_v211 he_v212 e_v212 v211
              store_step with ih.eo__24str_5fflatten s141 v212 _ hinv141 h64 (hG.rem hrem) h_v212 as ⟨v213, s142, hinv142, h_v213⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v210 dropping h_v212 v212
              step as ⟨e_v214, he_v214⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v214 (by rw [he_v214]; rfl) h_v210 h_v213 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v214, s143, hinv143, h_v214⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v210 h_v213 he_v214 e_v214 v210 v213
              ite_done hinv143 hG with (eo_ite_true_rep _ hx_210 h_v214)
            · ite_branch hbv_210
              step as ⟨e_v215, he_v215⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s138 e_v215 (by rw [he_v215]; exact empty_args) hinv138 h64 as ⟨v215, s139, hinv139, h_v215⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v209 he_v215 e_v215 v209
              step as ⟨e_v216, he_v216⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s139 e_v216 (by rw [he_v216]; exact empty_args) hinv139 h64 as ⟨v216, s140, hinv140, h_v216⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping he_v216 e_v216
              step as ⟨e_v217, he_v217⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v217 (by rw [he_v217]; rfl) h_v216 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v217, s141, hinv141, h_v217⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping h_v216 he_v217 e_v217 v216
              store_step with ih.eo__24str_5fflatten s141 v217 _ hinv141 h64 (hG.rem hrem) h_v217 as ⟨v218, s142, hinv142, h_v218⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v215 dropping h_v217 v217
              step as ⟨e_v219, he_v219⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v219 (by rw [he_v219]; rfl) h_v215 h_v218 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v219, s143, hinv143, h_v219⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v215 h_v218 he_v219 e_v219 v215 v218
              store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v220, s144, hinv144, h_v220⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping
              store_step with ih.eo__24re_5fflatten s144 v220 a1 _ _ hinv144 h64 (hG.rem hrem) h_v220 h_a1 as ⟨v221, s145, hinv145, h_v221⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping h_v220 v220
              step as ⟨e_v222, he_v222⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s145 e_v222 (by rw [he_v222]; exact empty_args) hinv145 h64 as ⟨v222, s146, hinv146, h_v222⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 dropping he_v222 e_v222
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s146 _ _ rfl hinv146 h64 as ⟨v223, s147, hinv147, h_v223⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 h_v222 dropping
              store_step with Store.apply_rep s147 v222 v223 _ _ hinv147 h64 h_v222 h_v223 (by ns_tac) (by ns_tac) as ⟨v224, s148, hinv148, h_v224⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v221 dropping h_v222 h_v223 v222 v223
              store_step with ih.eo__24re_5frev_5fmap_5frev s148 v221 v224 _ _ hinv148 h64 (hG.rem hrem) h_v221 h_v224 as ⟨v225, s149, hinv149, h_v225⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 dropping h_v221 h_v224 v221 v224
              step as ⟨e_v226, he_v226⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s149 e_v226 (by rw [he_v226]; exact empty_args) hinv149 h64 as ⟨v226, s150, hinv150, h_v226⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 dropping he_v226 e_v226
              step as ⟨e_v227, he_v227⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s150 e_v227 (by rw [he_v227]; exact empty_args) hinv150 h64 as ⟨v227, s151, hinv151, h_v227⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping he_v227 e_v227
              step as ⟨e_v228, he_v228⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s151 e_v228 (by rw [he_v228]; rfl) h_v227 h_a0 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v228, s152, hinv152, h_v228⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping h_v227 he_v228 e_v228 v227
              store_step with ih.eo__24str_5fflatten s152 v228 _ hinv152 h64 (hG.rem hrem) h_v228 as ⟨v229, s153, hinv153, h_v229⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 h_v226 dropping h_v228 v228
              step as ⟨e_v230, he_v230⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s153 e_v230 (by rw [he_v230]; rfl) h_v226 h_v229 hinv153 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v230, s154, hinv154, h_v230⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v219 h_v225 dropping h_v226 h_v229 he_v230 e_v230 v226 v229
              store_step with ih.eo__24str_5fre_5fconsume_5frec s154 v219 v225 v230 _ _ _ hinv154 h64 (hG.rem hrem) h_v219 h_v225 h_v230 as ⟨v231, s155, hinv155, h_v231⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v219 h_v225 h_v230 v219 v225 v230
              store_step with ih.eo__24str_5fmembership_5fstr s155 v231 _ hinv155 h64 (hG.rem hrem) h_v231 as ⟨v232, s156, hinv156, h_v232⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v231 v231
              ite_done hinv156 hG with (eo_ite_false_rep _ hx_210 h_v232)
            · ite_branch hbv_210
              ite_stuck hinv138 hG with hx_210)
          store_step with h_ite_v233 as ⟨v233, s139, hinv139, h_v233⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_ite_v233 h_v209 hinv138 s138 v209
          step as ⟨e_v234, he_v234⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s139 e_v234 (by rw [he_v234]; rfl) h_v184 h_v233 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v234, s140, hinv140, h_v234⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v184 h_v233 he_v234 hinv139 e_v234 s139 v184 v233
          store_step with Store.literal_boolean_spec s140 true hinv140 h64 as ⟨v235, s141, hinv141, h_v235⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping hinv140 s140
          store_step with Store.literal_boolean_spec s141 false hinv141 h64 as ⟨v236, s142, hinv142, h_v236⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping hinv141 s141
          step as ⟨e_v237, he_v237⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s142 e_v237 (by rw [he_v237]; exact empty_args) hinv142 h64 as ⟨v237, s143, hinv143, h_v237⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping he_v237 hinv142 e_v237 s142
          step as ⟨e_v238, he_v238⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s143 e_v238 (by rw [he_v238]; exact empty_args) hinv143 h64 as ⟨v238, s144, hinv144, h_v238⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping he_v238 hinv143 e_v238 s143
          step as ⟨e_v239, he_v239⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s144 e_v239 (by rw [he_v239]; rfl) h_v238 h_a0 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v239, s145, hinv145, h_v239⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v238 he_v239 hinv144 e_v239 s144 v238
          store_step with ih.eo__24str_5fflatten s145 v239 _ hinv145 h64 (hG.rem hrem) h_v239 as ⟨v240, s146, hinv146, h_v240⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v239 hinv145 s145 v239
          step as ⟨e_v241, he_v241⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s146 e_v241 (by rw [he_v241]; rfl) h_v237 h_v240 hinv146 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v241, s147, hinv147, h_v241⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v237 h_v240 he_v241 hinv146 e_v241 s146 v237 v240
          store_step with Store.literal_boolean_spec s147 true hinv147 h64 as ⟨v242, s148, hinv148, h_v242⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping hinv147 s147
          store_step with ih.eo__24re_5fflatten s148 v242 a1 _ _ hinv148 h64 (hG.rem hrem) h_v242 h_a1 as ⟨v243, s149, hinv149, h_v243⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping h_v242 hinv148 s148 v242
          step as ⟨e_v244, he_v244⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s149 e_v244 (by rw [he_v244]; exact empty_args) hinv149 h64 as ⟨v244, s150, hinv150, h_v244⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 dropping he_v244 hinv149 e_v244 s149
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s150 _ _ rfl hinv150 h64 as ⟨v245, s151, hinv151, h_v245⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 h_v244 dropping hinv150 s150
          store_step with Store.apply_rep s151 v244 v245 _ _ hinv151 h64 h_v244 h_v245 (by ns_tac) (by ns_tac) as ⟨v246, s152, hinv152, h_v246⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 dropping h_v244 h_v245 hinv151 s151 v244 v245
          store_step with ih.eo__24re_5frev_5fmap_5frev s152 v243 v246 _ _ hinv152 h64 (hG.rem hrem) h_v243 h_v246 as ⟨v247, s153, hinv153, h_v247⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping h_v243 h_v246 hinv152 s152 v243 v246
          step as ⟨e_v248, he_v248⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s153 e_v248 (by rw [he_v248]; exact empty_args) hinv153 h64 as ⟨v248, s154, hinv154, h_v248⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 dropping he_v248 hinv153 e_v248 s153
          step as ⟨e_v249, he_v249⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s154 e_v249 (by rw [he_v249]; exact empty_args) hinv154 h64 as ⟨v249, s155, hinv155, h_v249⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping he_v249 hinv154 e_v249 s154
          step as ⟨e_v250, he_v250⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v250 (by rw [he_v250]; rfl) h_v249 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v250, s156, hinv156, h_v250⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping h_v249 he_v250 hinv155 e_v250 s155 v249
          store_step with ih.eo__24str_5fflatten s156 v250 _ hinv156 h64 (hG.rem hrem) h_v250 as ⟨v251, s157, hinv157, h_v251⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping h_v250 hinv156 s156 v250
          step as ⟨e_v252, he_v252⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v252 (by rw [he_v252]; rfl) h_v248 h_v251 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v252, s158, hinv158, h_v252⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 dropping h_v248 h_v251 he_v252 hinv157 e_v252 s157 v248 v251
          store_step with ih.eo__24str_5fre_5fconsume_5frec s158 v241 v247 v252 _ _ _ hinv158 h64 (hG.rem hrem) h_v241 h_v247 h_v252 as ⟨v253, s159, hinv159, h_v253⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v241 h_v247 h_v252 hinv158 s158 v241 v247 v252
          store_step with ih.eo__24str_5fmembership_5fre s159 v253 _ hinv159 h64 (hG.rem hrem) h_v253 as ⟨v254, s160, hinv160, h_v254⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v253 hinv159 s159 v253
          step as ⟨e_v255, he_v255⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s160 e_v255 (by rw [he_v255]; exact empty_args) hinv160 h64 as ⟨v255, s161, hinv161, h_v255⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 dropping he_v255 hinv160 e_v255 s160
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s161 _ _ rfl hinv161 h64 as ⟨v256, s162, hinv162, h_v256⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 h_v255 dropping hinv161 s161
          store_step with Store.apply_rep s162 v255 v256 _ _ hinv162 h64 h_v255 h_v256 (by ns_tac) (by ns_tac) as ⟨v257, s163, hinv163, h_v257⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 dropping h_v255 h_v256 hinv162 s162 v255 v256
          step as ⟨e_v258, he_v258⟩
          store_step with Store.builtin_spec_eq s163 e_v258 (by rw [he_v258]; rfl) h_v254 h_v257 hinv163 h64 as ⟨v258, s164, hinv164, h_v258⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v254 h_v257 he_v258 hinv163 e_v258 s163 v254 v257
          step as ⟨e_v259, he_v259⟩
          store_step with Store.builtin_spec_not s164 e_v259 (by rw [he_v259]; rfl) h_v258 hinv164 h64 as ⟨v259, s165, hinv165, h_v259⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v258 he_v259 hinv164 e_v259 s164 v258
          step as ⟨e_v260, he_v260⟩
          store_step with Store.builtin_spec_and s165 e_v260 (by rw [he_v260]; rfl) h_v236 h_v259 hinv165 h64 as ⟨v260, s166, hinv166, h_v260⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v236 h_v259 he_v260 hinv165 e_v260 s165 v236 v259
          have h_ite_v285 := (show if_143_eo__24str_5fre_5fconsume s166 v260 a1 a0 ⦃ r s' => s'.Inv ∧ s166.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_143_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s166
            rcases Store.boolean_value_term h_v260 with ⟨hx_261, hbv_261⟩ | ⟨hx_261, hbv_261⟩ | ⟨hx_261, hbv_261⟩
            · ite_branch hbv_261
              store_step with Store.literal_boolean_spec s166 true hinv166 h64 as ⟨v261, s167, hinv167, h_v261⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v260 v260
              store_step with ih.eo__24re_5fflatten s167 v261 a1 _ _ hinv167 h64 (hG.rem hrem) h_v261 h_a1 as ⟨v262, s168, hinv168, h_v262⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v261 v261
              step as ⟨e_v263, he_v263⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s168 e_v263 (by rw [he_v263]; exact empty_args) hinv168 h64 as ⟨v263, s169, hinv169, h_v263⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v262 dropping he_v263 e_v263
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v264, s170, hinv170, h_v264⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v262 h_v263 dropping
              store_step with Store.apply_rep s170 v263 v264 _ _ hinv170 h64 h_v263 h_v264 (by ns_tac) (by ns_tac) as ⟨v265, s171, hinv171, h_v265⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v262 dropping h_v263 h_v264 v263 v264
              store_step with ih.eo__24re_5frev_5fmap_5frev s171 v262 v265 _ _ hinv171 h64 (hG.rem hrem) h_v262 h_v265 as ⟨v266, s172, hinv172, h_v266⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v262 h_v265 v262 v265
              ite_done hinv172 hG with (eo_ite_true_rep _ hx_261 h_v266)
            · ite_branch hbv_261
              step as ⟨e_v267, he_v267⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s166 e_v267 (by rw [he_v267]; exact empty_args) hinv166 h64 as ⟨v267, s167, hinv167, h_v267⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v260 he_v267 e_v267 v260
              step as ⟨e_v268, he_v268⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s167 e_v268 (by rw [he_v268]; exact empty_args) hinv167 h64 as ⟨v268, s168, hinv168, h_v268⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v267 dropping he_v268 e_v268
              step as ⟨e_v269, he_v269⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s168 e_v269 (by rw [he_v269]; rfl) h_v268 h_a0 hinv168 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v269, s169, hinv169, h_v269⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v267 dropping h_v268 he_v269 e_v269 v268
              store_step with ih.eo__24str_5fflatten s169 v269 _ hinv169 h64 (hG.rem hrem) h_v269 as ⟨v270, s170, hinv170, h_v270⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v267 dropping h_v269 v269
              step as ⟨e_v271, he_v271⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s170 e_v271 (by rw [he_v271]; rfl) h_v267 h_v270 hinv170 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v271, s171, hinv171, h_v271⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v267 h_v270 he_v271 e_v271 v267 v270
              store_step with Store.literal_boolean_spec s171 true hinv171 h64 as ⟨v272, s172, hinv172, h_v272⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 dropping
              store_step with ih.eo__24re_5fflatten s172 v272 a1 _ _ hinv172 h64 (hG.rem hrem) h_v272 h_a1 as ⟨v273, s173, hinv173, h_v273⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 dropping h_v272 v272
              step as ⟨e_v274, he_v274⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s173 e_v274 (by rw [he_v274]; exact empty_args) hinv173 h64 as ⟨v274, s174, hinv174, h_v274⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v273 dropping he_v274 e_v274
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s174 _ _ rfl hinv174 h64 as ⟨v275, s175, hinv175, h_v275⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v273 h_v274 dropping
              store_step with Store.apply_rep s175 v274 v275 _ _ hinv175 h64 h_v274 h_v275 (by ns_tac) (by ns_tac) as ⟨v276, s176, hinv176, h_v276⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v273 dropping h_v274 h_v275 v274 v275
              store_step with ih.eo__24re_5frev_5fmap_5frev s176 v273 v276 _ _ hinv176 h64 (hG.rem hrem) h_v273 h_v276 as ⟨v277, s177, hinv177, h_v277⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 dropping h_v273 h_v276 v273 v276
              step as ⟨e_v278, he_v278⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s177 e_v278 (by rw [he_v278]; exact empty_args) hinv177 h64 as ⟨v278, s178, hinv178, h_v278⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v277 dropping he_v278 e_v278
              step as ⟨e_v279, he_v279⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s178 e_v279 (by rw [he_v279]; exact empty_args) hinv178 h64 as ⟨v279, s179, hinv179, h_v279⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v277 h_v278 dropping he_v279 e_v279
              step as ⟨e_v280, he_v280⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s179 e_v280 (by rw [he_v280]; rfl) h_v279 h_a0 hinv179 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v280, s180, hinv180, h_v280⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v277 h_v278 dropping h_v279 he_v280 e_v280 v279
              store_step with ih.eo__24str_5fflatten s180 v280 _ hinv180 h64 (hG.rem hrem) h_v280 as ⟨v281, s181, hinv181, h_v281⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v277 h_v278 dropping h_v280 v280
              step as ⟨e_v282, he_v282⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s181 e_v282 (by rw [he_v282]; rfl) h_v278 h_v281 hinv181 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v282, s182, hinv182, h_v282⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v271 h_v277 dropping h_v278 h_v281 he_v282 e_v282 v278 v281
              store_step with ih.eo__24str_5fre_5fconsume_5frec s182 v271 v277 v282 _ _ _ hinv182 h64 (hG.rem hrem) h_v271 h_v277 h_v282 as ⟨v283, s183, hinv183, h_v283⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v271 h_v277 h_v282 v271 v277 v282
              store_step with ih.eo__24str_5fmembership_5fre s183 v283 _ hinv183 h64 (hG.rem hrem) h_v283 as ⟨v284, s184, hinv184, h_v284⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v283 v283
              ite_done hinv184 hG with (eo_ite_false_rep _ hx_261 h_v284)
            · ite_branch hbv_261
              ite_stuck hinv166 hG with hx_261)
          store_step with h_ite_v285 as ⟨v285, s167, hinv167, h_v285⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_ite_v285 h_v260 hinv166 s166 v260
          store_step with ih.eo__24re_5fflatten s167 v235 v285 _ _ hinv167 h64 (hG.rem hrem) h_v235 h_v285 as ⟨v286, s168, hinv168, h_v286⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping h_v235 h_v285 hinv167 s167 v235 v285
          step as ⟨e_v287, he_v287⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s168 e_v287 (by rw [he_v287]; exact empty_args) hinv168 h64 as ⟨v287, s169, hinv169, h_v287⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 dropping he_v287 hinv168 e_v287 s168
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v288, s170, hinv170, h_v288⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 h_v287 dropping hinv169 s169
          store_step with Store.apply_rep s170 v287 v288 _ _ hinv170 h64 h_v287 h_v288 (by ns_tac) (by ns_tac) as ⟨v289, s171, hinv171, h_v289⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 dropping h_v287 h_v288 hinv170 s170 v287 v288
          store_step with ih.eo__24re_5frev_5fmap_5frev s171 v286 v289 _ _ hinv171 h64 (hG.rem hrem) h_v286 h_v289 as ⟨v290, s172, hinv172, h_v290⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping h_v286 h_v289 hinv171 s171 v286 v289
          step as ⟨e_v291, he_v291⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s172 e_v291 (by rw [he_v291]; exact empty_args) hinv172 h64 as ⟨v291, s173, hinv173, h_v291⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 dropping he_v291 hinv172 e_v291 s172
          store_step with Store.literal_boolean_spec s173 false hinv173 h64 as ⟨v292, s174, hinv174, h_v292⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping hinv173 s173
          step as ⟨e_v293, he_v293⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s174 e_v293 (by rw [he_v293]; exact empty_args) hinv174 h64 as ⟨v293, s175, hinv175, h_v293⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping he_v293 hinv174 e_v293 s174
          step as ⟨e_v294, he_v294⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s175 e_v294 (by rw [he_v294]; exact empty_args) hinv175 h64 as ⟨v294, s176, hinv176, h_v294⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping he_v294 hinv175 e_v294 s175
          step as ⟨e_v295, he_v295⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s176 e_v295 (by rw [he_v295]; rfl) h_v294 h_a0 hinv176 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v295, s177, hinv177, h_v295⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping h_v294 he_v295 hinv176 e_v295 s176 v294
          store_step with ih.eo__24str_5fflatten s177 v295 _ hinv177 h64 (hG.rem hrem) h_v295 as ⟨v296, s178, hinv178, h_v296⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping h_v295 hinv177 s177 v295
          step as ⟨e_v297, he_v297⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s178 e_v297 (by rw [he_v297]; rfl) h_v293 h_v296 hinv178 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v297, s179, hinv179, h_v297⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v293 h_v296 he_v297 hinv178 e_v297 s178 v293 v296
          store_step with Store.literal_boolean_spec s179 true hinv179 h64 as ⟨v298, s180, hinv180, h_v298⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping hinv179 s179
          store_step with ih.eo__24re_5fflatten s180 v298 a1 _ _ hinv180 h64 (hG.rem hrem) h_v298 h_a1 as ⟨v299, s181, hinv181, h_v299⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping h_v298 hinv180 s180 v298
          step as ⟨e_v300, he_v300⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s181 e_v300 (by rw [he_v300]; exact empty_args) hinv181 h64 as ⟨v300, s182, hinv182, h_v300⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 dropping he_v300 hinv181 e_v300 s181
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s182 _ _ rfl hinv182 h64 as ⟨v301, s183, hinv183, h_v301⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 h_v300 dropping hinv182 s182
          store_step with Store.apply_rep s183 v300 v301 _ _ hinv183 h64 h_v300 h_v301 (by ns_tac) (by ns_tac) as ⟨v302, s184, hinv184, h_v302⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 dropping h_v300 h_v301 hinv183 s183 v300 v301
          store_step with ih.eo__24re_5frev_5fmap_5frev s184 v299 v302 _ _ hinv184 h64 (hG.rem hrem) h_v299 h_v302 as ⟨v303, s185, hinv185, h_v303⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping h_v299 h_v302 hinv184 s184 v299 v302
          step as ⟨e_v304, he_v304⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s185 e_v304 (by rw [he_v304]; exact empty_args) hinv185 h64 as ⟨v304, s186, hinv186, h_v304⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 dropping he_v304 hinv185 e_v304 s185
          step as ⟨e_v305, he_v305⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s186 e_v305 (by rw [he_v305]; exact empty_args) hinv186 h64 as ⟨v305, s187, hinv187, h_v305⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping he_v305 hinv186 e_v305 s186
          step as ⟨e_v306, he_v306⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s187 e_v306 (by rw [he_v306]; rfl) h_v305 h_a0 hinv187 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v306, s188, hinv188, h_v306⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping h_v305 he_v306 hinv187 e_v306 s187 v305
          store_step with ih.eo__24str_5fflatten s188 v306 _ hinv188 h64 (hG.rem hrem) h_v306 as ⟨v307, s189, hinv189, h_v307⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping h_v306 hinv188 s188 v306
          step as ⟨e_v308, he_v308⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s189 e_v308 (by rw [he_v308]; rfl) h_v304 h_v307 hinv189 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v308, s190, hinv190, h_v308⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 dropping h_v304 h_v307 he_v308 hinv189 e_v308 s189 v304 v307
          store_step with ih.eo__24str_5fre_5fconsume_5frec s190 v297 v303 v308 _ _ _ hinv190 h64 (hG.rem hrem) h_v297 h_v303 h_v308 as ⟨v309, s191, hinv191, h_v309⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v297 h_v303 h_v308 hinv190 s190 v297 v303 v308
          store_step with ih.eo__24str_5fmembership_5fre s191 v309 _ hinv191 h64 (hG.rem hrem) h_v309 as ⟨v310, s192, hinv192, h_v310⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v309 hinv191 s191 v309
          step as ⟨e_v311, he_v311⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s192 e_v311 (by rw [he_v311]; exact empty_args) hinv192 h64 as ⟨v311, s193, hinv193, h_v311⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 dropping he_v311 hinv192 e_v311 s192
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s193 _ _ rfl hinv193 h64 as ⟨v312, s194, hinv194, h_v312⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 h_v311 dropping hinv193 s193
          store_step with Store.apply_rep s194 v311 v312 _ _ hinv194 h64 h_v311 h_v312 (by ns_tac) (by ns_tac) as ⟨v313, s195, hinv195, h_v313⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 dropping h_v311 h_v312 hinv194 s194 v311 v312
          step as ⟨e_v314, he_v314⟩
          store_step with Store.builtin_spec_eq s195 e_v314 (by rw [he_v314]; rfl) h_v310 h_v313 hinv195 h64 as ⟨v314, s196, hinv196, h_v314⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v310 h_v313 he_v314 hinv195 e_v314 s195 v310 v313
          step as ⟨e_v315, he_v315⟩
          store_step with Store.builtin_spec_not s196 e_v315 (by rw [he_v315]; rfl) h_v314 hinv196 h64 as ⟨v315, s197, hinv197, h_v315⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v314 he_v315 hinv196 e_v315 s196 v314
          step as ⟨e_v316, he_v316⟩
          store_step with Store.builtin_spec_and s197 e_v316 (by rw [he_v316]; rfl) h_v292 h_v315 hinv197 h64 as ⟨v316, s198, hinv198, h_v316⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v292 h_v315 he_v316 hinv197 e_v316 s197 v292 v315
          have h_ite_v340 := (show if_145_eo__24str_5fre_5fconsume s198 v316 a0 a1 ⦃ r s' => s'.Inv ∧ s198.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_145_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s198
            rcases Store.boolean_value_term h_v316 with ⟨hx_317, hbv_317⟩ | ⟨hx_317, hbv_317⟩ | ⟨hx_317, hbv_317⟩
            · ite_branch hbv_317
              step as ⟨e_v317, he_v317⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s198 e_v317 (by rw [he_v317]; exact empty_args) hinv198 h64 as ⟨v317, s199, hinv199, h_v317⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v316 he_v317 e_v317 v316
              step as ⟨e_v318, he_v318⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s199 e_v318 (by rw [he_v318]; exact empty_args) hinv199 h64 as ⟨v318, s200, hinv200, h_v318⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v317 dropping he_v318 e_v318
              step as ⟨e_v319, he_v319⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s200 e_v319 (by rw [he_v319]; rfl) h_v318 h_a0 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v319, s201, hinv201, h_v319⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v317 dropping h_v318 he_v319 e_v319 v318
              store_step with ih.eo__24str_5fflatten s201 v319 _ hinv201 h64 (hG.rem hrem) h_v319 as ⟨v320, s202, hinv202, h_v320⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v317 dropping h_v319 v319
              step as ⟨e_v321, he_v321⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s202 e_v321 (by rw [he_v321]; rfl) h_v317 h_v320 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v321, s203, hinv203, h_v321⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v317 h_v320 he_v321 e_v321 v317 v320
              ite_done hinv203 hG with (eo_ite_true_rep _ hx_317 h_v321)
            · ite_branch hbv_317
              step as ⟨e_v322, he_v322⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s198 e_v322 (by rw [he_v322]; exact empty_args) hinv198 h64 as ⟨v322, s199, hinv199, h_v322⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v316 he_v322 e_v322 v316
              step as ⟨e_v323, he_v323⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s199 e_v323 (by rw [he_v323]; exact empty_args) hinv199 h64 as ⟨v323, s200, hinv200, h_v323⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v322 dropping he_v323 e_v323
              step as ⟨e_v324, he_v324⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s200 e_v324 (by rw [he_v324]; rfl) h_v323 h_a0 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v324, s201, hinv201, h_v324⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v322 dropping h_v323 he_v324 e_v324 v323
              store_step with ih.eo__24str_5fflatten s201 v324 _ hinv201 h64 (hG.rem hrem) h_v324 as ⟨v325, s202, hinv202, h_v325⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v322 dropping h_v324 v324
              step as ⟨e_v326, he_v326⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s202 e_v326 (by rw [he_v326]; rfl) h_v322 h_v325 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v326, s203, hinv203, h_v326⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v322 h_v325 he_v326 e_v326 v322 v325
              store_step with Store.literal_boolean_spec s203 true hinv203 h64 as ⟨v327, s204, hinv204, h_v327⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 dropping
              store_step with ih.eo__24re_5fflatten s204 v327 a1 _ _ hinv204 h64 (hG.rem hrem) h_v327 h_a1 as ⟨v328, s205, hinv205, h_v328⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 dropping h_v327 v327
              step as ⟨e_v329, he_v329⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s205 e_v329 (by rw [he_v329]; exact empty_args) hinv205 h64 as ⟨v329, s206, hinv206, h_v329⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v328 dropping he_v329 e_v329
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s206 _ _ rfl hinv206 h64 as ⟨v330, s207, hinv207, h_v330⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v328 h_v329 dropping
              store_step with Store.apply_rep s207 v329 v330 _ _ hinv207 h64 h_v329 h_v330 (by ns_tac) (by ns_tac) as ⟨v331, s208, hinv208, h_v331⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v328 dropping h_v329 h_v330 v329 v330
              store_step with ih.eo__24re_5frev_5fmap_5frev s208 v328 v331 _ _ hinv208 h64 (hG.rem hrem) h_v328 h_v331 as ⟨v332, s209, hinv209, h_v332⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 dropping h_v328 h_v331 v328 v331
              step as ⟨e_v333, he_v333⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s209 e_v333 (by rw [he_v333]; exact empty_args) hinv209 h64 as ⟨v333, s210, hinv210, h_v333⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v332 dropping he_v333 e_v333
              step as ⟨e_v334, he_v334⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s210 e_v334 (by rw [he_v334]; exact empty_args) hinv210 h64 as ⟨v334, s211, hinv211, h_v334⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v332 h_v333 dropping he_v334 e_v334
              step as ⟨e_v335, he_v335⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s211 e_v335 (by rw [he_v335]; rfl) h_v334 h_a0 hinv211 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v335, s212, hinv212, h_v335⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v332 h_v333 dropping h_v334 he_v335 e_v335 v334
              store_step with ih.eo__24str_5fflatten s212 v335 _ hinv212 h64 (hG.rem hrem) h_v335 as ⟨v336, s213, hinv213, h_v336⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v332 h_v333 dropping h_v335 v335
              step as ⟨e_v337, he_v337⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s213 e_v337 (by rw [he_v337]; rfl) h_v333 h_v336 hinv213 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v337, s214, hinv214, h_v337⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v326 h_v332 dropping h_v333 h_v336 he_v337 e_v337 v333 v336
              store_step with ih.eo__24str_5fre_5fconsume_5frec s214 v326 v332 v337 _ _ _ hinv214 h64 (hG.rem hrem) h_v326 h_v332 h_v337 as ⟨v338, s215, hinv215, h_v338⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v326 h_v332 h_v337 v326 v332 v337
              store_step with ih.eo__24str_5fmembership_5fstr s215 v338 _ hinv215 h64 (hG.rem hrem) h_v338 as ⟨v339, s216, hinv216, h_v339⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v338 v338
              ite_done hinv216 hG with (eo_ite_false_rep _ hx_317 h_v339)
            · ite_branch hbv_317
              ite_stuck hinv198 hG with hx_317)
          store_step with h_ite_v340 as ⟨v340, s199, hinv199, h_v340⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_ite_v340 h_v316 hinv198 s198 v316
          step as ⟨e_v341, he_v341⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s199 e_v341 (by rw [he_v341]; rfl) h_v291 h_v340 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v341, s200, hinv200, h_v341⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 dropping h_v291 h_v340 he_v341 hinv199 e_v341 s199 v291 v340
          store_step with ih.eo__24str_5fre_5fconsume_5frec s200 v234 v290 v341 _ _ _ hinv200 h64 (hG.rem hrem) h_v234 h_v290 h_v341 as ⟨v342, s201, hinv201, h_v342⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v234 h_v290 h_v341 hinv200 s200 v234 v290 v341
          store_step with ih.eo__24str_5fmembership_5fstr s201 v342 _ hinv201 h64 (hG.rem hrem) h_v342 as ⟨v343, s202, hinv202, h_v343⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v342 hinv201 s201 v342
          store_step with ih.eo__24str_5fcollect s202 v343 _ hinv202 h64 (hG.rem hrem) h_v343 as ⟨v344, s203, hinv203, h_v344⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v343 hinv202 s202 v343
          step as ⟨e_v345, he_v345⟩
          store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s203 e_v345 (by rw [he_v345]; rfl) h_v183 h_v344 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v345, s204, hinv204, h_v345⟩ growing hG carrying h_a0 h_a1 h_v182 dropping h_v183 h_v344 he_v345 hinv203 e_v345 s203 v183 v344
          store_step with Store.apply_mk_rep s204 v182 v345 _ _ hinv204 h64 h_v182 h_v345 as ⟨v346, s205, hinv205, h_v346⟩ growing hG carrying h_a0 h_a1 dropping h_v182 h_v345 hinv204 s204 v182 v345
          step as ⟨e_v347, he_v347⟩
          store_step with CtorSpec.eo_re_2e_2b_2b.construct s205 e_v347 (by rw [he_v347]; exact empty_args) hinv205 h64 as ⟨v347, s206, hinv206, h_v347⟩ growing hG carrying h_a0 h_a1 h_v346 dropping he_v347 hinv205 e_v347 s205
          store_step with Store.literal_boolean_spec s206 true hinv206 h64 as ⟨v348, s207, hinv207, h_v348⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 dropping hinv206 s206
          step as ⟨e_v349, he_v349⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s207 e_v349 (by rw [he_v349]; exact empty_args) hinv207 h64 as ⟨v349, s208, hinv208, h_v349⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 dropping he_v349 hinv207 e_v349 s207
          store_step with Store.literal_boolean_spec s208 false hinv208 h64 as ⟨v350, s209, hinv209, h_v350⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping hinv208 s208
          step as ⟨e_v351, he_v351⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s209 e_v351 (by rw [he_v351]; exact empty_args) hinv209 h64 as ⟨v351, s210, hinv210, h_v351⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping he_v351 hinv209 e_v351 s209
          step as ⟨e_v352, he_v352⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s210 e_v352 (by rw [he_v352]; exact empty_args) hinv210 h64 as ⟨v352, s211, hinv211, h_v352⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping he_v352 hinv210 e_v352 s210
          step as ⟨e_v353, he_v353⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s211 e_v353 (by rw [he_v353]; rfl) h_v352 h_a0 hinv211 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v353, s212, hinv212, h_v353⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping h_v352 he_v353 hinv211 e_v353 s211 v352
          store_step with ih.eo__24str_5fflatten s212 v353 _ hinv212 h64 (hG.rem hrem) h_v353 as ⟨v354, s213, hinv213, h_v354⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping h_v353 hinv212 s212 v353
          step as ⟨e_v355, he_v355⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s213 e_v355 (by rw [he_v355]; rfl) h_v351 h_v354 hinv213 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v355, s214, hinv214, h_v355⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v351 h_v354 he_v355 hinv213 e_v355 s213 v351 v354
          store_step with Store.literal_boolean_spec s214 true hinv214 h64 as ⟨v356, s215, hinv215, h_v356⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping hinv214 s214
          store_step with ih.eo__24re_5fflatten s215 v356 a1 _ _ hinv215 h64 (hG.rem hrem) h_v356 h_a1 as ⟨v357, s216, hinv216, h_v357⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping h_v356 hinv215 s215 v356
          step as ⟨e_v358, he_v358⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s216 e_v358 (by rw [he_v358]; exact empty_args) hinv216 h64 as ⟨v358, s217, hinv217, h_v358⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 dropping he_v358 hinv216 e_v358 s216
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v359, s218, hinv218, h_v359⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 h_v358 dropping hinv217 s217
          store_step with Store.apply_rep s218 v358 v359 _ _ hinv218 h64 h_v358 h_v359 (by ns_tac) (by ns_tac) as ⟨v360, s219, hinv219, h_v360⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 dropping h_v358 h_v359 hinv218 s218 v358 v359
          store_step with ih.eo__24re_5frev_5fmap_5frev s219 v357 v360 _ _ hinv219 h64 (hG.rem hrem) h_v357 h_v360 as ⟨v361, s220, hinv220, h_v361⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping h_v357 h_v360 hinv219 s219 v357 v360
          step as ⟨e_v362, he_v362⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s220 e_v362 (by rw [he_v362]; exact empty_args) hinv220 h64 as ⟨v362, s221, hinv221, h_v362⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 dropping he_v362 hinv220 e_v362 s220
          step as ⟨e_v363, he_v363⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s221 e_v363 (by rw [he_v363]; exact empty_args) hinv221 h64 as ⟨v363, s222, hinv222, h_v363⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping he_v363 hinv221 e_v363 s221
          step as ⟨e_v364, he_v364⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s222 e_v364 (by rw [he_v364]; rfl) h_v363 h_a0 hinv222 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v364, s223, hinv223, h_v364⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping h_v363 he_v364 hinv222 e_v364 s222 v363
          store_step with ih.eo__24str_5fflatten s223 v364 _ hinv223 h64 (hG.rem hrem) h_v364 as ⟨v365, s224, hinv224, h_v365⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping h_v364 hinv223 s223 v364
          step as ⟨e_v366, he_v366⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s224 e_v366 (by rw [he_v366]; rfl) h_v362 h_v365 hinv224 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v366, s225, hinv225, h_v366⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 dropping h_v362 h_v365 he_v366 hinv224 e_v366 s224 v362 v365
          store_step with ih.eo__24str_5fre_5fconsume_5frec s225 v355 v361 v366 _ _ _ hinv225 h64 (hG.rem hrem) h_v355 h_v361 h_v366 as ⟨v367, s226, hinv226, h_v367⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v355 h_v361 h_v366 hinv225 s225 v355 v361 v366
          store_step with ih.eo__24str_5fmembership_5fre s226 v367 _ hinv226 h64 (hG.rem hrem) h_v367 as ⟨v368, s227, hinv227, h_v368⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v367 hinv226 s226 v367
          step as ⟨e_v369, he_v369⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s227 e_v369 (by rw [he_v369]; exact empty_args) hinv227 h64 as ⟨v369, s228, hinv228, h_v369⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 dropping he_v369 hinv227 e_v369 s227
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s228 _ _ rfl hinv228 h64 as ⟨v370, s229, hinv229, h_v370⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 h_v369 dropping hinv228 s228
          store_step with Store.apply_rep s229 v369 v370 _ _ hinv229 h64 h_v369 h_v370 (by ns_tac) (by ns_tac) as ⟨v371, s230, hinv230, h_v371⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 dropping h_v369 h_v370 hinv229 s229 v369 v370
          step as ⟨e_v372, he_v372⟩
          store_step with Store.builtin_spec_eq s230 e_v372 (by rw [he_v372]; rfl) h_v368 h_v371 hinv230 h64 as ⟨v372, s231, hinv231, h_v372⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v368 h_v371 he_v372 hinv230 e_v372 s230 v368 v371
          step as ⟨e_v373, he_v373⟩
          store_step with Store.builtin_spec_not s231 e_v373 (by rw [he_v373]; rfl) h_v372 hinv231 h64 as ⟨v373, s232, hinv232, h_v373⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v372 he_v373 hinv231 e_v373 s231 v372
          step as ⟨e_v374, he_v374⟩
          store_step with Store.builtin_spec_and s232 e_v374 (by rw [he_v374]; rfl) h_v350 h_v373 hinv232 h64 as ⟨v374, s233, hinv233, h_v374⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v350 h_v373 he_v374 hinv232 e_v374 s232 v350 v373
          have h_ite_v398 := (show if_147_eo__24str_5fre_5fconsume s233 v374 a0 a1 ⦃ r s' => s'.Inv ∧ s233.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_147_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s233
            rcases Store.boolean_value_term h_v374 with ⟨hx_375, hbv_375⟩ | ⟨hx_375, hbv_375⟩ | ⟨hx_375, hbv_375⟩
            · ite_branch hbv_375
              step as ⟨e_v375, he_v375⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s233 e_v375 (by rw [he_v375]; exact empty_args) hinv233 h64 as ⟨v375, s234, hinv234, h_v375⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v374 he_v375 e_v375 v374
              step as ⟨e_v376, he_v376⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s234 e_v376 (by rw [he_v376]; exact empty_args) hinv234 h64 as ⟨v376, s235, hinv235, h_v376⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v375 dropping he_v376 e_v376
              step as ⟨e_v377, he_v377⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v377 (by rw [he_v377]; rfl) h_v376 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v377, s236, hinv236, h_v377⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v375 dropping h_v376 he_v377 e_v377 v376
              store_step with ih.eo__24str_5fflatten s236 v377 _ hinv236 h64 (hG.rem hrem) h_v377 as ⟨v378, s237, hinv237, h_v378⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v375 dropping h_v377 v377
              step as ⟨e_v379, he_v379⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v379 (by rw [he_v379]; rfl) h_v375 h_v378 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v379, s238, hinv238, h_v379⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v375 h_v378 he_v379 e_v379 v375 v378
              ite_done hinv238 hG with (eo_ite_true_rep _ hx_375 h_v379)
            · ite_branch hbv_375
              step as ⟨e_v380, he_v380⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s233 e_v380 (by rw [he_v380]; exact empty_args) hinv233 h64 as ⟨v380, s234, hinv234, h_v380⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v374 he_v380 e_v380 v374
              step as ⟨e_v381, he_v381⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s234 e_v381 (by rw [he_v381]; exact empty_args) hinv234 h64 as ⟨v381, s235, hinv235, h_v381⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v380 dropping he_v381 e_v381
              step as ⟨e_v382, he_v382⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v382 (by rw [he_v382]; rfl) h_v381 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v382, s236, hinv236, h_v382⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v380 dropping h_v381 he_v382 e_v382 v381
              store_step with ih.eo__24str_5fflatten s236 v382 _ hinv236 h64 (hG.rem hrem) h_v382 as ⟨v383, s237, hinv237, h_v383⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v380 dropping h_v382 v382
              step as ⟨e_v384, he_v384⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v384 (by rw [he_v384]; rfl) h_v380 h_v383 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v384, s238, hinv238, h_v384⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v380 h_v383 he_v384 e_v384 v380 v383
              store_step with Store.literal_boolean_spec s238 true hinv238 h64 as ⟨v385, s239, hinv239, h_v385⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 dropping
              store_step with ih.eo__24re_5fflatten s239 v385 a1 _ _ hinv239 h64 (hG.rem hrem) h_v385 h_a1 as ⟨v386, s240, hinv240, h_v386⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 dropping h_v385 v385
              step as ⟨e_v387, he_v387⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s240 e_v387 (by rw [he_v387]; exact empty_args) hinv240 h64 as ⟨v387, s241, hinv241, h_v387⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v386 dropping he_v387 e_v387
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s241 _ _ rfl hinv241 h64 as ⟨v388, s242, hinv242, h_v388⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v386 h_v387 dropping
              store_step with Store.apply_rep s242 v387 v388 _ _ hinv242 h64 h_v387 h_v388 (by ns_tac) (by ns_tac) as ⟨v389, s243, hinv243, h_v389⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v386 dropping h_v387 h_v388 v387 v388
              store_step with ih.eo__24re_5frev_5fmap_5frev s243 v386 v389 _ _ hinv243 h64 (hG.rem hrem) h_v386 h_v389 as ⟨v390, s244, hinv244, h_v390⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 dropping h_v386 h_v389 v386 v389
              step as ⟨e_v391, he_v391⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s244 e_v391 (by rw [he_v391]; exact empty_args) hinv244 h64 as ⟨v391, s245, hinv245, h_v391⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v390 dropping he_v391 e_v391
              step as ⟨e_v392, he_v392⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s245 e_v392 (by rw [he_v392]; exact empty_args) hinv245 h64 as ⟨v392, s246, hinv246, h_v392⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v390 h_v391 dropping he_v392 e_v392
              step as ⟨e_v393, he_v393⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s246 e_v393 (by rw [he_v393]; rfl) h_v392 h_a0 hinv246 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v393, s247, hinv247, h_v393⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v390 h_v391 dropping h_v392 he_v393 e_v393 v392
              store_step with ih.eo__24str_5fflatten s247 v393 _ hinv247 h64 (hG.rem hrem) h_v393 as ⟨v394, s248, hinv248, h_v394⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v390 h_v391 dropping h_v393 v393
              step as ⟨e_v395, he_v395⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s248 e_v395 (by rw [he_v395]; rfl) h_v391 h_v394 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v395, s249, hinv249, h_v395⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v384 h_v390 dropping h_v391 h_v394 he_v395 e_v395 v391 v394
              store_step with ih.eo__24str_5fre_5fconsume_5frec s249 v384 v390 v395 _ _ _ hinv249 h64 (hG.rem hrem) h_v384 h_v390 h_v395 as ⟨v396, s250, hinv250, h_v396⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v384 h_v390 h_v395 v384 v390 v395
              store_step with ih.eo__24str_5fmembership_5fstr s250 v396 _ hinv250 h64 (hG.rem hrem) h_v396 as ⟨v397, s251, hinv251, h_v397⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v396 v396
              ite_done hinv251 hG with (eo_ite_false_rep _ hx_375 h_v397)
            · ite_branch hbv_375
              ite_stuck hinv233 hG with hx_375)
          store_step with h_ite_v398 as ⟨v398, s234, hinv234, h_v398⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_ite_v398 h_v374 hinv233 s233 v374
          step as ⟨e_v399, he_v399⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s234 e_v399 (by rw [he_v399]; rfl) h_v349 h_v398 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v399, s235, hinv235, h_v399⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 dropping h_v349 h_v398 he_v399 hinv234 e_v399 s234 v349 v398
          store_step with Store.literal_boolean_spec s235 true hinv235 h64 as ⟨v400, s236, hinv236, h_v400⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping hinv235 s235
          store_step with Store.literal_boolean_spec s236 false hinv236 h64 as ⟨v401, s237, hinv237, h_v401⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping hinv236 s236
          step as ⟨e_v402, he_v402⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s237 e_v402 (by rw [he_v402]; exact empty_args) hinv237 h64 as ⟨v402, s238, hinv238, h_v402⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping he_v402 hinv237 e_v402 s237
          step as ⟨e_v403, he_v403⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s238 e_v403 (by rw [he_v403]; exact empty_args) hinv238 h64 as ⟨v403, s239, hinv239, h_v403⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping he_v403 hinv238 e_v403 s238
          step as ⟨e_v404, he_v404⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s239 e_v404 (by rw [he_v404]; rfl) h_v403 h_a0 hinv239 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v404, s240, hinv240, h_v404⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping h_v403 he_v404 hinv239 e_v404 s239 v403
          store_step with ih.eo__24str_5fflatten s240 v404 _ hinv240 h64 (hG.rem hrem) h_v404 as ⟨v405, s241, hinv241, h_v405⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping h_v404 hinv240 s240 v404
          step as ⟨e_v406, he_v406⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s241 e_v406 (by rw [he_v406]; rfl) h_v402 h_v405 hinv241 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v406, s242, hinv242, h_v406⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v402 h_v405 he_v406 hinv241 e_v406 s241 v402 v405
          store_step with Store.literal_boolean_spec s242 true hinv242 h64 as ⟨v407, s243, hinv243, h_v407⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping hinv242 s242
          store_step with ih.eo__24re_5fflatten s243 v407 a1 _ _ hinv243 h64 (hG.rem hrem) h_v407 h_a1 as ⟨v408, s244, hinv244, h_v408⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping h_v407 hinv243 s243 v407
          step as ⟨e_v409, he_v409⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s244 e_v409 (by rw [he_v409]; exact empty_args) hinv244 h64 as ⟨v409, s245, hinv245, h_v409⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 dropping he_v409 hinv244 e_v409 s244
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s245 _ _ rfl hinv245 h64 as ⟨v410, s246, hinv246, h_v410⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 h_v409 dropping hinv245 s245
          store_step with Store.apply_rep s246 v409 v410 _ _ hinv246 h64 h_v409 h_v410 (by ns_tac) (by ns_tac) as ⟨v411, s247, hinv247, h_v411⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 dropping h_v409 h_v410 hinv246 s246 v409 v410
          store_step with ih.eo__24re_5frev_5fmap_5frev s247 v408 v411 _ _ hinv247 h64 (hG.rem hrem) h_v408 h_v411 as ⟨v412, s248, hinv248, h_v412⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping h_v408 h_v411 hinv247 s247 v408 v411
          step as ⟨e_v413, he_v413⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s248 e_v413 (by rw [he_v413]; exact empty_args) hinv248 h64 as ⟨v413, s249, hinv249, h_v413⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 dropping he_v413 hinv248 e_v413 s248
          step as ⟨e_v414, he_v414⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s249 e_v414 (by rw [he_v414]; exact empty_args) hinv249 h64 as ⟨v414, s250, hinv250, h_v414⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping he_v414 hinv249 e_v414 s249
          step as ⟨e_v415, he_v415⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s250 e_v415 (by rw [he_v415]; rfl) h_v414 h_a0 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v415, s251, hinv251, h_v415⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping h_v414 he_v415 hinv250 e_v415 s250 v414
          store_step with ih.eo__24str_5fflatten s251 v415 _ hinv251 h64 (hG.rem hrem) h_v415 as ⟨v416, s252, hinv252, h_v416⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping h_v415 hinv251 s251 v415
          step as ⟨e_v417, he_v417⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s252 e_v417 (by rw [he_v417]; rfl) h_v413 h_v416 hinv252 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v417, s253, hinv253, h_v417⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 dropping h_v413 h_v416 he_v417 hinv252 e_v417 s252 v413 v416
          store_step with ih.eo__24str_5fre_5fconsume_5frec s253 v406 v412 v417 _ _ _ hinv253 h64 (hG.rem hrem) h_v406 h_v412 h_v417 as ⟨v418, s254, hinv254, h_v418⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v406 h_v412 h_v417 hinv253 s253 v406 v412 v417
          store_step with ih.eo__24str_5fmembership_5fre s254 v418 _ hinv254 h64 (hG.rem hrem) h_v418 as ⟨v419, s255, hinv255, h_v419⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v418 hinv254 s254 v418
          step as ⟨e_v420, he_v420⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s255 e_v420 (by rw [he_v420]; exact empty_args) hinv255 h64 as ⟨v420, s256, hinv256, h_v420⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 dropping he_v420 hinv255 e_v420 s255
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s256 _ _ rfl hinv256 h64 as ⟨v421, s257, hinv257, h_v421⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 h_v420 dropping hinv256 s256
          store_step with Store.apply_rep s257 v420 v421 _ _ hinv257 h64 h_v420 h_v421 (by ns_tac) (by ns_tac) as ⟨v422, s258, hinv258, h_v422⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 dropping h_v420 h_v421 hinv257 s257 v420 v421
          step as ⟨e_v423, he_v423⟩
          store_step with Store.builtin_spec_eq s258 e_v423 (by rw [he_v423]; rfl) h_v419 h_v422 hinv258 h64 as ⟨v423, s259, hinv259, h_v423⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v419 h_v422 he_v423 hinv258 e_v423 s258 v419 v422
          step as ⟨e_v424, he_v424⟩
          store_step with Store.builtin_spec_not s259 e_v424 (by rw [he_v424]; rfl) h_v423 hinv259 h64 as ⟨v424, s260, hinv260, h_v424⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v423 he_v424 hinv259 e_v424 s259 v423
          step as ⟨e_v425, he_v425⟩
          store_step with Store.builtin_spec_and s260 e_v425 (by rw [he_v425]; rfl) h_v401 h_v424 hinv260 h64 as ⟨v425, s261, hinv261, h_v425⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v401 h_v424 he_v425 hinv260 e_v425 s260 v401 v424
          have h_ite_v450 := (show if_149_eo__24str_5fre_5fconsume s261 v425 a1 a0 ⦃ r s' => s'.Inv ∧ s261.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_149_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s261
            rcases Store.boolean_value_term h_v425 with ⟨hx_426, hbv_426⟩ | ⟨hx_426, hbv_426⟩ | ⟨hx_426, hbv_426⟩
            · ite_branch hbv_426
              store_step with Store.literal_boolean_spec s261 true hinv261 h64 as ⟨v426, s262, hinv262, h_v426⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v425 v425
              store_step with ih.eo__24re_5fflatten s262 v426 a1 _ _ hinv262 h64 (hG.rem hrem) h_v426 h_a1 as ⟨v427, s263, hinv263, h_v427⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v426 v426
              step as ⟨e_v428, he_v428⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s263 e_v428 (by rw [he_v428]; exact empty_args) hinv263 h64 as ⟨v428, s264, hinv264, h_v428⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v427 dropping he_v428 e_v428
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v429, s265, hinv265, h_v429⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v427 h_v428 dropping
              store_step with Store.apply_rep s265 v428 v429 _ _ hinv265 h64 h_v428 h_v429 (by ns_tac) (by ns_tac) as ⟨v430, s266, hinv266, h_v430⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v427 dropping h_v428 h_v429 v428 v429
              store_step with ih.eo__24re_5frev_5fmap_5frev s266 v427 v430 _ _ hinv266 h64 (hG.rem hrem) h_v427 h_v430 as ⟨v431, s267, hinv267, h_v431⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v427 h_v430 v427 v430
              ite_done hinv267 hG with (eo_ite_true_rep _ hx_426 h_v431)
            · ite_branch hbv_426
              step as ⟨e_v432, he_v432⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s261 e_v432 (by rw [he_v432]; exact empty_args) hinv261 h64 as ⟨v432, s262, hinv262, h_v432⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v425 he_v432 e_v432 v425
              step as ⟨e_v433, he_v433⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s262 e_v433 (by rw [he_v433]; exact empty_args) hinv262 h64 as ⟨v433, s263, hinv263, h_v433⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v432 dropping he_v433 e_v433
              step as ⟨e_v434, he_v434⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s263 e_v434 (by rw [he_v434]; rfl) h_v433 h_a0 hinv263 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v434, s264, hinv264, h_v434⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v432 dropping h_v433 he_v434 e_v434 v433
              store_step with ih.eo__24str_5fflatten s264 v434 _ hinv264 h64 (hG.rem hrem) h_v434 as ⟨v435, s265, hinv265, h_v435⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v432 dropping h_v434 v434
              step as ⟨e_v436, he_v436⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s265 e_v436 (by rw [he_v436]; rfl) h_v432 h_v435 hinv265 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v436, s266, hinv266, h_v436⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v432 h_v435 he_v436 e_v436 v432 v435
              store_step with Store.literal_boolean_spec s266 true hinv266 h64 as ⟨v437, s267, hinv267, h_v437⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 dropping
              store_step with ih.eo__24re_5fflatten s267 v437 a1 _ _ hinv267 h64 (hG.rem hrem) h_v437 h_a1 as ⟨v438, s268, hinv268, h_v438⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 dropping h_v437 v437
              step as ⟨e_v439, he_v439⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s268 e_v439 (by rw [he_v439]; exact empty_args) hinv268 h64 as ⟨v439, s269, hinv269, h_v439⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v438 dropping he_v439 e_v439
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s269 _ _ rfl hinv269 h64 as ⟨v440, s270, hinv270, h_v440⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v438 h_v439 dropping
              store_step with Store.apply_rep s270 v439 v440 _ _ hinv270 h64 h_v439 h_v440 (by ns_tac) (by ns_tac) as ⟨v441, s271, hinv271, h_v441⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v438 dropping h_v439 h_v440 v439 v440
              store_step with ih.eo__24re_5frev_5fmap_5frev s271 v438 v441 _ _ hinv271 h64 (hG.rem hrem) h_v438 h_v441 as ⟨v442, s272, hinv272, h_v442⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 dropping h_v438 h_v441 v438 v441
              step as ⟨e_v443, he_v443⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s272 e_v443 (by rw [he_v443]; exact empty_args) hinv272 h64 as ⟨v443, s273, hinv273, h_v443⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v442 dropping he_v443 e_v443
              step as ⟨e_v444, he_v444⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s273 e_v444 (by rw [he_v444]; exact empty_args) hinv273 h64 as ⟨v444, s274, hinv274, h_v444⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v442 h_v443 dropping he_v444 e_v444
              step as ⟨e_v445, he_v445⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s274 e_v445 (by rw [he_v445]; rfl) h_v444 h_a0 hinv274 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v445, s275, hinv275, h_v445⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v442 h_v443 dropping h_v444 he_v445 e_v445 v444
              store_step with ih.eo__24str_5fflatten s275 v445 _ hinv275 h64 (hG.rem hrem) h_v445 as ⟨v446, s276, hinv276, h_v446⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v442 h_v443 dropping h_v445 v445
              step as ⟨e_v447, he_v447⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s276 e_v447 (by rw [he_v447]; rfl) h_v443 h_v446 hinv276 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v447, s277, hinv277, h_v447⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v436 h_v442 dropping h_v443 h_v446 he_v447 e_v447 v443 v446
              store_step with ih.eo__24str_5fre_5fconsume_5frec s277 v436 v442 v447 _ _ _ hinv277 h64 (hG.rem hrem) h_v436 h_v442 h_v447 as ⟨v448, s278, hinv278, h_v448⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v436 h_v442 h_v447 v436 v442 v447
              store_step with ih.eo__24str_5fmembership_5fre s278 v448 _ hinv278 h64 (hG.rem hrem) h_v448 as ⟨v449, s279, hinv279, h_v449⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v448 v448
              ite_done hinv279 hG with (eo_ite_false_rep _ hx_426 h_v449)
            · ite_branch hbv_426
              ite_stuck hinv261 hG with hx_426)
          store_step with h_ite_v450 as ⟨v450, s262, hinv262, h_v450⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_ite_v450 h_v425 hinv261 s261 v425
          store_step with ih.eo__24re_5fflatten s262 v400 v450 _ _ hinv262 h64 (hG.rem hrem) h_v400 h_v450 as ⟨v451, s263, hinv263, h_v451⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping h_v400 h_v450 hinv262 s262 v400 v450
          step as ⟨e_v452, he_v452⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s263 e_v452 (by rw [he_v452]; exact empty_args) hinv263 h64 as ⟨v452, s264, hinv264, h_v452⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 dropping he_v452 hinv263 e_v452 s263
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v453, s265, hinv265, h_v453⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 h_v452 dropping hinv264 s264
          store_step with Store.apply_rep s265 v452 v453 _ _ hinv265 h64 h_v452 h_v453 (by ns_tac) (by ns_tac) as ⟨v454, s266, hinv266, h_v454⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 dropping h_v452 h_v453 hinv265 s265 v452 v453
          store_step with ih.eo__24re_5frev_5fmap_5frev s266 v451 v454 _ _ hinv266 h64 (hG.rem hrem) h_v451 h_v454 as ⟨v455, s267, hinv267, h_v455⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping h_v451 h_v454 hinv266 s266 v451 v454
          step as ⟨e_v456, he_v456⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s267 e_v456 (by rw [he_v456]; exact empty_args) hinv267 h64 as ⟨v456, s268, hinv268, h_v456⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 dropping he_v456 hinv267 e_v456 s267
          store_step with Store.literal_boolean_spec s268 false hinv268 h64 as ⟨v457, s269, hinv269, h_v457⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping hinv268 s268
          step as ⟨e_v458, he_v458⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s269 e_v458 (by rw [he_v458]; exact empty_args) hinv269 h64 as ⟨v458, s270, hinv270, h_v458⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping he_v458 hinv269 e_v458 s269
          step as ⟨e_v459, he_v459⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s270 e_v459 (by rw [he_v459]; exact empty_args) hinv270 h64 as ⟨v459, s271, hinv271, h_v459⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping he_v459 hinv270 e_v459 s270
          step as ⟨e_v460, he_v460⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s271 e_v460 (by rw [he_v460]; rfl) h_v459 h_a0 hinv271 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v460, s272, hinv272, h_v460⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping h_v459 he_v460 hinv271 e_v460 s271 v459
          store_step with ih.eo__24str_5fflatten s272 v460 _ hinv272 h64 (hG.rem hrem) h_v460 as ⟨v461, s273, hinv273, h_v461⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping h_v460 hinv272 s272 v460
          step as ⟨e_v462, he_v462⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s273 e_v462 (by rw [he_v462]; rfl) h_v458 h_v461 hinv273 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v462, s274, hinv274, h_v462⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v458 h_v461 he_v462 hinv273 e_v462 s273 v458 v461
          store_step with Store.literal_boolean_spec s274 true hinv274 h64 as ⟨v463, s275, hinv275, h_v463⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping hinv274 s274
          store_step with ih.eo__24re_5fflatten s275 v463 a1 _ _ hinv275 h64 (hG.rem hrem) h_v463 h_a1 as ⟨v464, s276, hinv276, h_v464⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping h_v463 hinv275 s275 v463
          step as ⟨e_v465, he_v465⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s276 e_v465 (by rw [he_v465]; exact empty_args) hinv276 h64 as ⟨v465, s277, hinv277, h_v465⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 dropping he_v465 hinv276 e_v465 s276
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s277 _ _ rfl hinv277 h64 as ⟨v466, s278, hinv278, h_v466⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 h_v465 dropping hinv277 s277
          store_step with Store.apply_rep s278 v465 v466 _ _ hinv278 h64 h_v465 h_v466 (by ns_tac) (by ns_tac) as ⟨v467, s279, hinv279, h_v467⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 dropping h_v465 h_v466 hinv278 s278 v465 v466
          store_step with ih.eo__24re_5frev_5fmap_5frev s279 v464 v467 _ _ hinv279 h64 (hG.rem hrem) h_v464 h_v467 as ⟨v468, s280, hinv280, h_v468⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping h_v464 h_v467 hinv279 s279 v464 v467
          step as ⟨e_v469, he_v469⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s280 e_v469 (by rw [he_v469]; exact empty_args) hinv280 h64 as ⟨v469, s281, hinv281, h_v469⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 dropping he_v469 hinv280 e_v469 s280
          step as ⟨e_v470, he_v470⟩
          store_step with CtorSpec.eo_str_2e_2b_2b.construct s281 e_v470 (by rw [he_v470]; exact empty_args) hinv281 h64 as ⟨v470, s282, hinv282, h_v470⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping he_v470 hinv281 e_v470 s281
          step as ⟨e_v471, he_v471⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s282 e_v471 (by rw [he_v471]; rfl) h_v470 h_a0 hinv282 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v471, s283, hinv283, h_v471⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping h_v470 he_v471 hinv282 e_v471 s282 v470
          store_step with ih.eo__24str_5fflatten s283 v471 _ hinv283 h64 (hG.rem hrem) h_v471 as ⟨v472, s284, hinv284, h_v472⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping h_v471 hinv283 s283 v471
          step as ⟨e_v473, he_v473⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s284 e_v473 (by rw [he_v473]; rfl) h_v469 h_v472 hinv284 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v473, s285, hinv285, h_v473⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 dropping h_v469 h_v472 he_v473 hinv284 e_v473 s284 v469 v472
          store_step with ih.eo__24str_5fre_5fconsume_5frec s285 v462 v468 v473 _ _ _ hinv285 h64 (hG.rem hrem) h_v462 h_v468 h_v473 as ⟨v474, s286, hinv286, h_v474⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v462 h_v468 h_v473 hinv285 s285 v462 v468 v473
          store_step with ih.eo__24str_5fmembership_5fre s286 v474 _ hinv286 h64 (hG.rem hrem) h_v474 as ⟨v475, s287, hinv287, h_v475⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v474 hinv286 s286 v474
          step as ⟨e_v476, he_v476⟩
          store_step with CtorSpec.eo_str_2eto_5fre.construct s287 e_v476 (by rw [he_v476]; exact empty_args) hinv287 h64 as ⟨v476, s288, hinv288, h_v476⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 dropping he_v476 hinv287 e_v476 s287
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s288 _ _ rfl hinv288 h64 as ⟨v477, s289, hinv289, h_v477⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 h_v476 dropping hinv288 s288
          store_step with Store.apply_rep s289 v476 v477 _ _ hinv289 h64 h_v476 h_v477 (by ns_tac) (by ns_tac) as ⟨v478, s290, hinv290, h_v478⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 dropping h_v476 h_v477 hinv289 s289 v476 v477
          step as ⟨e_v479, he_v479⟩
          store_step with Store.builtin_spec_eq s290 e_v479 (by rw [he_v479]; rfl) h_v475 h_v478 hinv290 h64 as ⟨v479, s291, hinv291, h_v479⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v475 h_v478 he_v479 hinv290 e_v479 s290 v475 v478
          step as ⟨e_v480, he_v480⟩
          store_step with Store.builtin_spec_not s291 e_v480 (by rw [he_v480]; rfl) h_v479 hinv291 h64 as ⟨v480, s292, hinv292, h_v480⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v479 he_v480 hinv291 e_v480 s291 v479
          step as ⟨e_v481, he_v481⟩
          store_step with Store.builtin_spec_and s292 e_v481 (by rw [he_v481]; rfl) h_v457 h_v480 hinv292 h64 as ⟨v481, s293, hinv293, h_v481⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v457 h_v480 he_v481 hinv292 e_v481 s292 v457 v480
          have h_ite_v505 := (show if_151_eo__24str_5fre_5fconsume s293 v481 a0 a1 ⦃ r s' => s'.Inv ∧ s293.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_151_eo__24str_5fre_5fconsume
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s293
            rcases Store.boolean_value_term h_v481 with ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩
            · ite_branch hbv_482
              step as ⟨e_v482, he_v482⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s293 e_v482 (by rw [he_v482]; exact empty_args) hinv293 h64 as ⟨v482, s294, hinv294, h_v482⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v481 he_v482 e_v482 v481
              step as ⟨e_v483, he_v483⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s294 e_v483 (by rw [he_v483]; exact empty_args) hinv294 h64 as ⟨v483, s295, hinv295, h_v483⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v482 dropping he_v483 e_v483
              step as ⟨e_v484, he_v484⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s295 e_v484 (by rw [he_v484]; rfl) h_v483 h_a0 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v484, s296, hinv296, h_v484⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v482 dropping h_v483 he_v484 e_v484 v483
              store_step with ih.eo__24str_5fflatten s296 v484 _ hinv296 h64 (hG.rem hrem) h_v484 as ⟨v485, s297, hinv297, h_v485⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v482 dropping h_v484 v484
              step as ⟨e_v486, he_v486⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s297 e_v486 (by rw [he_v486]; rfl) h_v482 h_v485 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v486, s298, hinv298, h_v486⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v482 h_v485 he_v486 e_v486 v482 v485
              ite_done hinv298 hG with (eo_ite_true_rep _ hx_482 h_v486)
            · ite_branch hbv_482
              step as ⟨e_v487, he_v487⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s293 e_v487 (by rw [he_v487]; exact empty_args) hinv293 h64 as ⟨v487, s294, hinv294, h_v487⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v481 he_v487 e_v487 v481
              step as ⟨e_v488, he_v488⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s294 e_v488 (by rw [he_v488]; exact empty_args) hinv294 h64 as ⟨v488, s295, hinv295, h_v488⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v487 dropping he_v488 e_v488
              step as ⟨e_v489, he_v489⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s295 e_v489 (by rw [he_v489]; rfl) h_v488 h_a0 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v489, s296, hinv296, h_v489⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v487 dropping h_v488 he_v489 e_v489 v488
              store_step with ih.eo__24str_5fflatten s296 v489 _ hinv296 h64 (hG.rem hrem) h_v489 as ⟨v490, s297, hinv297, h_v490⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v487 dropping h_v489 v489
              step as ⟨e_v491, he_v491⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s297 e_v491 (by rw [he_v491]; rfl) h_v487 h_v490 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v491, s298, hinv298, h_v491⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v487 h_v490 he_v491 e_v491 v487 v490
              store_step with Store.literal_boolean_spec s298 true hinv298 h64 as ⟨v492, s299, hinv299, h_v492⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 dropping
              store_step with ih.eo__24re_5fflatten s299 v492 a1 _ _ hinv299 h64 (hG.rem hrem) h_v492 h_a1 as ⟨v493, s300, hinv300, h_v493⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 dropping h_a1 h_v492 v492
              step as ⟨e_v494, he_v494⟩
              store_step with CtorSpec.eo_str_2eto_5fre.construct s300 e_v494 (by rw [he_v494]; exact empty_args) hinv300 h64 as ⟨v494, s301, hinv301, h_v494⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v493 dropping he_v494 e_v494
              try simp only [eostring.EoString.from_code_points, Std.bind_ok]
              store_step with Store.literal_str_vec_spec s301 _ _ rfl hinv301 h64 as ⟨v495, s302, hinv302, h_v495⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v493 h_v494 dropping hinv301 s301
              store_step with Store.apply_rep s302 v494 v495 _ _ hinv302 h64 h_v494 h_v495 (by ns_tac) (by ns_tac) as ⟨v496, s303, hinv303, h_v496⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v493 dropping h_v494 h_v495 hinv302 s302 v494 v495
              store_step with ih.eo__24re_5frev_5fmap_5frev s303 v493 v496 _ _ hinv303 h64 (hG.rem hrem) h_v493 h_v496 as ⟨v497, s304, hinv304, h_v497⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 dropping h_v493 h_v496 hinv303 s303 v493 v496
              step as ⟨e_v498, he_v498⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s304 e_v498 (by rw [he_v498]; exact empty_args) hinv304 h64 as ⟨v498, s305, hinv305, h_v498⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v497 dropping he_v498 hinv304 e_v498 s304
              step as ⟨e_v499, he_v499⟩
              store_step with CtorSpec.eo_str_2e_2b_2b.construct s305 e_v499 (by rw [he_v499]; exact empty_args) hinv305 h64 as ⟨v499, s306, hinv306, h_v499⟩ growing hG carrying h_a0 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v497 h_v498 dropping he_v499 hinv305 e_v499 s305
              step as ⟨e_v500, he_v500⟩
              store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s306 e_v500 (by rw [he_v500]; rfl) h_v499 h_a0 hinv306 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v500, s307, hinv307, h_v500⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v497 h_v498 dropping h_a0 h_v499 he_v500 hinv306 e_v500 s306 v499
              store_step with ih.eo__24str_5fflatten s307 v500 _ hinv307 h64 (hG.rem hrem) h_v500 as ⟨v501, s308, hinv308, h_v501⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v497 h_v498 dropping h_v500 hinv307 s307 v500
              step as ⟨e_v502, he_v502⟩
              store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s308 e_v502 (by rw [he_v502]; rfl) h_v498 h_v501 hinv308 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v502, s309, hinv309, h_v502⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v491 h_v497 dropping h_v498 h_v501 he_v502 hinv308 e_v502 s308 v498 v501
              store_step with ih.eo__24str_5fre_5fconsume_5frec s309 v491 v497 v502 _ _ _ hinv309 h64 (hG.rem hrem) h_v491 h_v497 h_v502 as ⟨v503, s310, hinv310, h_v503⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v491 h_v497 h_v502 hinv309 s309 v491 v497 v502
              store_step with ih.eo__24str_5fmembership_5fstr s310 v503 _ hinv310 h64 (hG.rem hrem) h_v503 as ⟨v504, s311, hinv311, h_v504⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v503 hinv310 s310 v503
              ite_done hinv311 hG with (eo_ite_false_rep _ hx_482 h_v504)
            · ite_branch hbv_482
              ite_stuck hinv293 hG with hx_482)
          store_step with h_ite_v505 as ⟨v505, s294, hinv294, h_v505⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_a0 h_a1 h_ite_v505 h_v481 hinv293 s293 v481
          step as ⟨e_v506, he_v506⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s294 e_v506 (by rw [he_v506]; rfl) h_v456 h_v505 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v506, s295, hinv295, h_v506⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 dropping h_v456 h_v505 he_v506 hinv294 e_v506 s294 v456 v505
          store_step with ih.eo__24str_5fre_5fconsume_5frec s295 v399 v455 v506 _ _ _ hinv295 h64 (hG.rem hrem) h_v399 h_v455 h_v506 as ⟨v507, s296, hinv296, h_v507⟩ growing hG carrying h_v346 h_v347 h_v348 dropping h_v399 h_v455 h_v506 hinv295 s295 v399 v455 v506
          store_step with ih.eo__24str_5fmembership_5fre s296 v507 _ hinv296 h64 (hG.rem hrem) h_v507 as ⟨v508, s297, hinv297, h_v508⟩ growing hG carrying h_v346 h_v347 h_v348 dropping h_v507 hinv296 s296 v507
          store_step with ih.eo__24re_5funflatten s297 v348 v508 _ _ hinv297 h64 (hG.rem hrem) h_v348 h_v508 as ⟨v509, s298, hinv298, h_v509⟩ growing hG carrying h_v346 h_v347 dropping h_v348 h_v508 hinv297 s297 v348 v508
          step as ⟨e_v510, he_v510⟩
          store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s298 e_v510 (by rw [he_v510]; rfl) h_v347 h_v509 hinv298 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v510, s299, hinv299, h_v510⟩ growing hG carrying h_v346 dropping h_v347 h_v509 he_v510 hinv298 e_v510 s298 v347 v509
          store_step with Store.apply_mk_rep s299 v346 v510 _ _ hinv299 h64 h_v346 h_v510 as ⟨v511, s300, hinv300, h_v511⟩ growing hG carrying dropping h_v346 h_v510 hinv299 s299 v346 v510
          ite_done hinv300 hG with (eo_ite_false_rep _ hx_181 h_v511)
        · ite_branch hbv_181
          ite_stuck hinv110 hG with hx_181)
      store_step with h_ite_v512 as ⟨v512, s111, hinv111, h_v512⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v512 h_v180 hinv110 s110 v180
      ite_done hinv111 hG with (eo_ite_false_rep _ hx_19 h_v512)
    · ite_branch hbv_19
      ite_stuck hinv19 hG with hx_19)
  store_step with h_ite_v513 as ⟨v513, s20, hinv20, h_v513⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v513 h_v18 hinv19 s19 v18
  case_done hinv20 hG with h_v513 in EoCases.__str_re_consume.case_1 using hn_a0 hn_a1

/-- logos's `__str_re_consume` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_consume x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume.case_0 x_a0 x_a1, EoCases.__str_re_consume.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume
  unfold EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1
  logos_eq

theorem body_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fre_5fconsume_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fre_5fconsume_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1

theorem eo__24str_5fre_5fconsume_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fconsume
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fre_5fconsume s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_consume x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
