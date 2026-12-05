module
public import $PROOFS$.Head
public import $PROOFS$.Part65
public import $PROOFS$.Part66
public import $PROOFS$.Part67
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

set_option maxHeartbeats 4380000 in
theorem case_13_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_13_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_13
  store_step with CtorSpec.eo_str_2eto_5flower.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_13
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2eto_5flower.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by scalar_tac) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2eto_5flower.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2esubstr.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo__40purify.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2eto_5flower.constant s56 hinv56 h64 as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping hinv56 s56
  store_step with Store.apply_rep s57 v59 v2 _ _ hinv57 h64 h_v59 h_v2 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping h_v59 hinv57 s57 v59
  store_step with Store.apply_rep s58 v58 v60 _ _ hinv58 h64 h_v58 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 h_v60 hinv58 s58 v58 v60
  store_step with Store.apply_rep s59 v57 v61 _ _ hinv59 h64 h_v57 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v61 hinv59 s59 v57 v61
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s60 _ _ rfl hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping hinv60 s60
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s61 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 h_v63 dropping he_v63 hinv61 e_v63 s61
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s62 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv62 h64 as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping h_v63 h_v64 he_v65 hinv62 e_v65 s62 v63 v64
  store_step with Store.apply_rep s63 v62 v65 _ _ hinv63 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v62 h_v65 hinv63 s63 v62 v65
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by scalar_tac) hinv64 h64 as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v66 dropping hinv64 s64
  store_step with Store.apply_rep s65 v66 v67 _ _ hinv65 h64 h_v66 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v66 h_v67 hinv65 s65 v66 v67
  store_step with Store.apply_rep s66 v56 v68 _ _ hinv66 h64 h_v56 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v68 hinv66 s66 v56 v68
  store_step with Store.apply_rep s67 v55 v69 _ _ hinv67 h64 h_v55 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v69 hinv67 s67 v55 v69
  store_step with CtorSpec.eo_ite.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_and.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping hinv69 s69
  store_step with CtorSpec.eo__3c_3d.constant s70 hinv70 h64 as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping hinv70 s70
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s71 65#u32 (65) (by scalar_tac) hinv71 h64 as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v73 dropping hinv71 s71
  store_step with Store.apply_rep s72 v73 v74 _ _ hinv72 h64 h_v73 h_v74 (by ns_tac) (by ns_tac) as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v73 h_v74 hinv72 s72 v73 v74
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s73 hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2esubstr.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping hinv74 s74
  store_step with Store.apply_rep s75 v77 v2 _ _ hinv75 h64 h_v77 h_v2 (by ns_tac) (by ns_tac) as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v77 hinv75 s75 v77
  step as ⟨e_v79, he_v79⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping hinv76 s76
  replace h_v79 := Represents.rep_of_eq h_v79 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v79]; decide)
  store_step with CtorSpec.eo_Int.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 h_v79 dropping he_v79 hinv77 e_v79 s77
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s78 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping h_v79 h_v80 he_v81 hinv78 e_v81 s78 v79 v80
  store_step with Store.apply_rep s79 v78 v81 _ _ hinv79 h64 h_v78 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v78 h_v81 hinv79 s79 v78 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 1#u32 (1) (by scalar_tac) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v76 v84 _ _ hinv82 h64 h_v76 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping h_v76 h_v84 hinv82 s82 v76 v84
  store_step with Store.apply_rep s83 v75 v85 _ _ hinv83 h64 h_v75 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v75 h_v85 hinv83 s83 v75 v85
  store_step with Store.apply_rep s84 v72 v86 _ _ hinv84 h64 h_v72 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v72 h_v86 hinv84 s84 v72 v86
  store_step with CtorSpec.eo_and.constant s85 hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping hinv85 s85
  store_step with CtorSpec.eo__3c_3d.constant s86 hinv86 h64 as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping hinv86 s86
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s87 hinv87 h64 as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping hinv87 s87
  store_step with CtorSpec.eo_str_2esubstr.constant s88 hinv88 h64 as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping hinv88 s88
  store_step with Store.apply_rep s89 v91 v2 _ _ hinv89 h64 h_v91 h_v2 (by ns_tac) (by ns_tac) as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v91 hinv89 s89 v91
  step as ⟨e_v93, he_v93⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping hinv90 s90
  replace h_v93 := Represents.rep_of_eq h_v93 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v93]; decide)
  store_step with CtorSpec.eo_Int.constant s91 hinv91 h64 as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 h_v93 dropping he_v93 hinv91 e_v93 s91
  step as ⟨e_v95, he_v95⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s92 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv92 h64 as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping h_v93 h_v94 he_v95 hinv92 e_v95 s92 v93 v94
  store_step with Store.apply_rep s93 v92 v95 _ _ hinv93 h64 h_v92 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v92 h_v95 hinv93 s93 v92 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s94 1#u32 (1) (by scalar_tac) hinv94 h64 as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v96 dropping hinv94 s94
  store_step with Store.apply_rep s95 v96 v97 _ _ hinv95 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v96 h_v97 hinv95 s95 v96 v97
  store_step with Store.apply_rep s96 v90 v98 _ _ hinv96 h64 h_v90 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping h_v90 h_v98 hinv96 s96 v90 v98
  store_step with Store.apply_rep s97 v89 v99 _ _ hinv97 h64 h_v89 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v89 h_v99 hinv97 s97 v89 v99
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s98 90#u32 (90) (by scalar_tac) hinv98 h64 as ⟨v101, s99, hinv99, h_v101⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v100 dropping hinv98 s98
  store_step with Store.apply_rep s99 v100 v101 _ _ hinv99 h64 h_v100 h_v101 (by ns_tac) (by ns_tac) as ⟨v102, s100, hinv100, h_v102⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v100 h_v101 hinv99 s99 v100 v101
  store_step with Store.apply_rep s100 v88 v102 _ _ hinv100 h64 h_v88 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s101, hinv101, h_v103⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v102 h_v88 hinv100 s100 v102 v88
  store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v104, s102, hinv102, h_v104⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v103 dropping hinv101 s101
  store_step with Store.apply_rep s102 v103 v104 _ _ hinv102 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s103, hinv103, h_v105⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v103 h_v104 hinv102 s102 v103 v104
  store_step with Store.apply_rep s103 v87 v105 _ _ hinv103 h64 h_v87 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s104, hinv104, h_v106⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v105 h_v87 hinv103 s103 v105 v87
  store_step with Store.apply_rep s104 v71 v106 _ _ hinv104 h64 h_v71 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s105, hinv105, h_v107⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v106 h_v71 hinv104 s104 v106 v71
  store_step with CtorSpec.eo__2b.constant s105 hinv105 h64 as ⟨v108, s106, hinv106, h_v108⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping hinv105 s105
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s106 hinv106 h64 as ⟨v109, s107, hinv107, h_v109⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping hinv106 s106
  store_step with CtorSpec.eo_str_2esubstr.constant s107 hinv107 h64 as ⟨v110, s108, hinv108, h_v110⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping hinv107 s107
  store_step with Store.apply_rep s108 v110 v2 _ _ hinv108 h64 h_v110 h_v2 (by ns_tac) (by ns_tac) as ⟨v111, s109, hinv109, h_v111⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v110 hinv108 s108 v110
  step as ⟨e_v112, he_v112⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s109 _ _ rfl hinv109 h64 as ⟨v112, s110, hinv110, h_v112⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping hinv109 s109
  replace h_v112 := Represents.rep_of_eq h_v112 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v112]; decide)
  store_step with CtorSpec.eo_Int.constant s110 hinv110 h64 as ⟨v113, s111, hinv111, h_v113⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 h_v112 dropping he_v112 hinv110 e_v112 s110
  step as ⟨e_v114, he_v114⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s111 e_v114 (by rw [he_v114]; rfl) h_v112 h_v113 hinv111 h64 as ⟨v114, s112, hinv112, h_v114⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping h_v112 h_v113 he_v114 hinv111 e_v114 s111 v112 v113
  store_step with Store.apply_rep s112 v111 v114 _ _ hinv112 h64 h_v111 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s113, hinv113, h_v115⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v111 h_v114 hinv112 s112 v111 v114
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by scalar_tac) hinv113 h64 as ⟨v116, s114, hinv114, h_v116⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v115 dropping hinv113 s113
  store_step with Store.apply_rep s114 v115 v116 _ _ hinv114 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s115, hinv115, h_v117⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v115 h_v116 hinv114 s114 v115 v116
  store_step with Store.apply_rep s115 v109 v117 _ _ hinv115 h64 h_v109 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s116, hinv116, h_v118⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping h_v109 h_v117 hinv115 s115 v109 v117
  store_step with Store.apply_rep s116 v108 v118 _ _ hinv116 h64 h_v108 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s117, hinv117, h_v119⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v108 h_v118 hinv116 s116 v108 v118
  store_step with CtorSpec.eo__2b.constant s117 hinv117 h64 as ⟨v120, s118, hinv118, h_v120⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping hinv117 s117
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s118 32#u32 (32) (by scalar_tac) hinv118 h64 as ⟨v121, s119, hinv119, h_v121⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v120 dropping hinv118 s118
  store_step with Store.apply_rep s119 v120 v121 _ _ hinv119 h64 h_v120 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s120, hinv120, h_v122⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v120 h_v121 hinv119 s119 v120 v121
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v123, s121, hinv121, h_v123⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v122 dropping hinv120 s120
  store_step with Store.apply_rep s121 v122 v123 _ _ hinv121 h64 h_v122 h_v123 (by ns_tac) (by ns_tac) as ⟨v124, s122, hinv122, h_v124⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v122 h_v123 hinv121 s121 v122 v123
  store_step with Store.apply_rep s122 v119 v124 _ _ hinv122 h64 h_v119 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s123, hinv123, h_v125⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v119 h_v124 hinv122 s122 v119 v124
  store_step with Store.apply_rep s123 v107 v125 _ _ hinv123 h64 h_v107 h_v125 (by ns_tac) (by ns_tac) as ⟨v126, s124, hinv124, h_v126⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v107 h_v125 hinv123 s123 v107 v125
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s124 hinv124 h64 as ⟨v127, s125, hinv125, h_v127⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping hinv124 s124
  store_step with CtorSpec.eo_str_2esubstr.constant s125 hinv125 h64 as ⟨v128, s126, hinv126, h_v128⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping hinv125 s125
  store_step with Store.apply_rep s126 v128 v2 _ _ hinv126 h64 h_v128 h_v2 (by ns_tac) (by ns_tac) as ⟨v129, s127, hinv127, h_v129⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v128 h_v2 hinv126 s126 v128 v2
  step as ⟨e_v130, he_v130⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s127 _ _ rfl hinv127 h64 as ⟨v130, s128, hinv128, h_v130⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping hinv127 s127
  replace h_v130 := Represents.rep_of_eq h_v130 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v130]; decide)
  store_step with CtorSpec.eo_Int.constant s128 hinv128 h64 as ⟨v131, s129, hinv129, h_v131⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 h_v130 dropping he_v130 hinv128 e_v130 s128
  step as ⟨e_v132, he_v132⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s129 e_v132 (by rw [he_v132]; rfl) h_v130 h_v131 hinv129 h64 as ⟨v132, s130, hinv130, h_v132⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping h_v130 h_v131 he_v132 hinv129 e_v132 s129 v130 v131
  store_step with Store.apply_rep s130 v129 v132 _ _ hinv130 h64 h_v129 h_v132 (by ns_tac) (by ns_tac) as ⟨v133, s131, hinv131, h_v133⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v129 h_v132 hinv130 s130 v129 v132
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 1#u32 (1) (by scalar_tac) hinv131 h64 as ⟨v134, s132, hinv132, h_v134⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v133 dropping hinv131 s131
  store_step with Store.apply_rep s132 v133 v134 _ _ hinv132 h64 h_v133 h_v134 (by ns_tac) (by ns_tac) as ⟨v135, s133, hinv133, h_v135⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v133 h_v134 hinv132 s132 v133 v134
  store_step with Store.apply_rep s133 v127 v135 _ _ hinv133 h64 h_v127 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s134, hinv134, h_v136⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping h_v127 h_v135 hinv133 s133 v127 v135
  store_step with Store.apply_rep s134 v126 v136 _ _ hinv134 h64 h_v126 h_v136 (by ns_tac) (by ns_tac) as ⟨v137, s135, hinv135, h_v137⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v126 h_v136 hinv134 s134 v126 v136
  store_step with Store.apply_rep s135 v70 v137 _ _ hinv135 h64 h_v70 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s136, hinv136, h_v138⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v137 h_v70 hinv135 s135 v137 v70
  store_step with Store.apply_rep s136 v54 v138 _ _ hinv136 h64 h_v54 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s137, hinv137, h_v139⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v138 h_v54 hinv136 s136 v138 v54
  store_step with Store.literal_boolean_spec s137 false hinv137 h64 as ⟨v140, s138, hinv138, h_v140⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v139 dropping hinv137 s137
  store_step with Store.apply_rep s138 v139 v140 _ _ hinv138 h64 h_v139 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s139, hinv139, h_v141⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v139 h_v140 hinv138 s138 v139 v140
  store_step with Store.apply_rep s139 v53 v141 _ _ hinv139 h64 h_v53 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s140, hinv140, h_v142⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v141 h_v53 hinv139 s139 v141 v53
  store_step with Store.apply_rep s140 v37 v142 _ _ hinv140 h64 h_v37 h_v142 (by ns_tac) (by ns_tac) as ⟨v143, s141, hinv141, h_v143⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v142 h_v37 hinv140 s140 v142 v37
  store_step with Store.apply_rep s141 v26 v143 _ _ hinv141 h64 h_v26 h_v143 (by ns_tac) (by ns_tac) as ⟨v144, s142, hinv142, h_v144⟩ growing hG carrying h_v16 h_v17 dropping h_v143 h_v26 hinv141 s141 v143 v26
  store_step with Store.apply_rep s142 v17 v144 _ _ hinv142 h64 h_v17 h_v144 (by ns_tac) (by ns_tac) as ⟨v145, s143, hinv143, h_v145⟩ growing hG carrying h_v16 dropping h_v144 h_v17 hinv142 s142 v144 v17
  store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v146, s144, hinv144, h_v146⟩ growing hG carrying h_v16 h_v145 dropping hinv143 s143
  store_step with Store.apply_rep s144 v145 v146 _ _ hinv144 h64 h_v145 h_v146 (by ns_tac) (by ns_tac) as ⟨v147, s145, hinv145, h_v147⟩ growing hG carrying h_v16 dropping h_v145 h_v146 hinv144 s144 v145 v146
  store_step with Store.apply_rep s145 v16 v147 _ _ hinv145 h64 h_v16 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s146, hinv146, h_v148⟩ growing hG carrying dropping h_v147 h_v16 hinv145 s145 v147 v16
  case_done hinv146 hG with h_v148 in EoCases.__str_reduction_pred.case_13 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 4380000 in
theorem case_14_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_14_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_14
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_14
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by scalar_tac) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo_str_2esubstr.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo__40purify.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s56 hinv56 h64 as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping hinv56 s56
  store_step with Store.apply_rep s57 v59 v2 _ _ hinv57 h64 h_v59 h_v2 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 h_v58 dropping h_v59 hinv57 s57 v59
  store_step with Store.apply_rep s58 v58 v60 _ _ hinv58 h64 h_v58 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 h_v60 hinv58 s58 v58 v60
  store_step with Store.apply_rep s59 v57 v61 _ _ hinv59 h64 h_v57 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v61 hinv59 s59 v57 v61
  step as ⟨e_v63, he_v63⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s60 _ _ rfl hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping hinv60 s60
  replace h_v63 := Represents.rep_of_eq h_v63 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v63]; decide)
  store_step with CtorSpec.eo_Int.constant s61 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 h_v63 dropping he_v63 hinv61 e_v63 s61
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s62 e_v65 (by rw [he_v65]; rfl) h_v63 h_v64 hinv62 h64 as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v62 dropping h_v63 h_v64 he_v65 hinv62 e_v65 s62 v63 v64
  store_step with Store.apply_rep s63 v62 v65 _ _ hinv63 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v62 h_v65 hinv63 s63 v62 v65
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by scalar_tac) hinv64 h64 as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v66 dropping hinv64 s64
  store_step with Store.apply_rep s65 v66 v67 _ _ hinv65 h64 h_v66 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v66 h_v67 hinv65 s65 v66 v67
  store_step with Store.apply_rep s66 v56 v68 _ _ hinv66 h64 h_v56 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v68 hinv66 s66 v56 v68
  store_step with Store.apply_rep s67 v55 v69 _ _ hinv67 h64 h_v55 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v69 hinv67 s67 v55 v69
  store_step with CtorSpec.eo_ite.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_and.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping hinv69 s69
  store_step with CtorSpec.eo__3c_3d.constant s70 hinv70 h64 as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping hinv70 s70
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s71 97#u32 (97) (by scalar_tac) hinv71 h64 as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v73 dropping hinv71 s71
  store_step with Store.apply_rep s72 v73 v74 _ _ hinv72 h64 h_v73 h_v74 (by ns_tac) (by ns_tac) as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v73 h_v74 hinv72 s72 v73 v74
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s73 hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping hinv73 s73
  store_step with CtorSpec.eo_str_2esubstr.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping hinv74 s74
  store_step with Store.apply_rep s75 v77 v2 _ _ hinv75 h64 h_v77 h_v2 (by ns_tac) (by ns_tac) as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v77 hinv75 s75 v77
  step as ⟨e_v79, he_v79⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping hinv76 s76
  replace h_v79 := Represents.rep_of_eq h_v79 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v79]; decide)
  store_step with CtorSpec.eo_Int.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 h_v79 dropping he_v79 hinv77 e_v79 s77
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s78 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v78 dropping h_v79 h_v80 he_v81 hinv78 e_v81 s78 v79 v80
  store_step with Store.apply_rep s79 v78 v81 _ _ hinv79 h64 h_v78 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v78 h_v81 hinv79 s79 v78 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 1#u32 (1) (by scalar_tac) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 h_v76 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v76 v84 _ _ hinv82 h64 h_v76 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 h_v75 dropping h_v76 h_v84 hinv82 s82 v76 v84
  store_step with Store.apply_rep s83 v75 v85 _ _ hinv83 h64 h_v75 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v72 dropping h_v75 h_v85 hinv83 s83 v75 v85
  store_step with Store.apply_rep s84 v72 v86 _ _ hinv84 h64 h_v72 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v72 h_v86 hinv84 s84 v72 v86
  store_step with CtorSpec.eo_and.constant s85 hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping hinv85 s85
  store_step with CtorSpec.eo__3c_3d.constant s86 hinv86 h64 as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping hinv86 s86
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s87 hinv87 h64 as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping hinv87 s87
  store_step with CtorSpec.eo_str_2esubstr.constant s88 hinv88 h64 as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping hinv88 s88
  store_step with Store.apply_rep s89 v91 v2 _ _ hinv89 h64 h_v91 h_v2 (by ns_tac) (by ns_tac) as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v91 hinv89 s89 v91
  step as ⟨e_v93, he_v93⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s90 _ _ rfl hinv90 h64 as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping hinv90 s90
  replace h_v93 := Represents.rep_of_eq h_v93 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v93]; decide)
  store_step with CtorSpec.eo_Int.constant s91 hinv91 h64 as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 h_v93 dropping he_v93 hinv91 e_v93 s91
  step as ⟨e_v95, he_v95⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s92 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv92 h64 as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v92 dropping h_v93 h_v94 he_v95 hinv92 e_v95 s92 v93 v94
  store_step with Store.apply_rep s93 v92 v95 _ _ hinv93 h64 h_v92 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v92 h_v95 hinv93 s93 v92 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s94 1#u32 (1) (by scalar_tac) hinv94 h64 as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 h_v96 dropping hinv94 s94
  store_step with Store.apply_rep s95 v96 v97 _ _ hinv95 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 h_v90 dropping h_v96 h_v97 hinv95 s95 v96 v97
  store_step with Store.apply_rep s96 v90 v98 _ _ hinv96 h64 h_v90 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v89 dropping h_v90 h_v98 hinv96 s96 v90 v98
  store_step with Store.apply_rep s97 v89 v99 _ _ hinv97 h64 h_v89 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v89 h_v99 hinv97 s97 v89 v99
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s98 122#u32 (122) (by scalar_tac) hinv98 h64 as ⟨v101, s99, hinv99, h_v101⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 h_v100 dropping hinv98 s98
  store_step with Store.apply_rep s99 v100 v101 _ _ hinv99 h64 h_v100 h_v101 (by ns_tac) (by ns_tac) as ⟨v102, s100, hinv100, h_v102⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v88 dropping h_v100 h_v101 hinv99 s99 v100 v101
  store_step with Store.apply_rep s100 v88 v102 _ _ hinv100 h64 h_v88 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s101, hinv101, h_v103⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v102 h_v88 hinv100 s100 v102 v88
  store_step with Store.literal_boolean_spec s101 true hinv101 h64 as ⟨v104, s102, hinv102, h_v104⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 h_v103 dropping hinv101 s101
  store_step with Store.apply_rep s102 v103 v104 _ _ hinv102 h64 h_v103 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s103, hinv103, h_v105⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 h_v87 dropping h_v103 h_v104 hinv102 s102 v103 v104
  store_step with Store.apply_rep s103 v87 v105 _ _ hinv103 h64 h_v87 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s104, hinv104, h_v106⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v71 dropping h_v105 h_v87 hinv103 s103 v105 v87
  store_step with Store.apply_rep s104 v71 v106 _ _ hinv104 h64 h_v71 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s105, hinv105, h_v107⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v106 h_v71 hinv104 s104 v106 v71
  store_step with CtorSpec.eo__2b.constant s105 hinv105 h64 as ⟨v108, s106, hinv106, h_v108⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping hinv105 s105
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s106 hinv106 h64 as ⟨v109, s107, hinv107, h_v109⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping hinv106 s106
  store_step with CtorSpec.eo_str_2esubstr.constant s107 hinv107 h64 as ⟨v110, s108, hinv108, h_v110⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping hinv107 s107
  store_step with Store.apply_rep s108 v110 v2 _ _ hinv108 h64 h_v110 h_v2 (by ns_tac) (by ns_tac) as ⟨v111, s109, hinv109, h_v111⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v110 hinv108 s108 v110
  step as ⟨e_v112, he_v112⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s109 _ _ rfl hinv109 h64 as ⟨v112, s110, hinv110, h_v112⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping hinv109 s109
  replace h_v112 := Represents.rep_of_eq h_v112 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v112]; decide)
  store_step with CtorSpec.eo_Int.constant s110 hinv110 h64 as ⟨v113, s111, hinv111, h_v113⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 h_v112 dropping he_v112 hinv110 e_v112 s110
  step as ⟨e_v114, he_v114⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s111 e_v114 (by rw [he_v114]; rfl) h_v112 h_v113 hinv111 h64 as ⟨v114, s112, hinv112, h_v114⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v111 dropping h_v112 h_v113 he_v114 hinv111 e_v114 s111 v112 v113
  store_step with Store.apply_rep s112 v111 v114 _ _ hinv112 h64 h_v111 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s113, hinv113, h_v115⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v111 h_v114 hinv112 s112 v111 v114
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by scalar_tac) hinv113 h64 as ⟨v116, s114, hinv114, h_v116⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 h_v115 dropping hinv113 s113
  store_step with Store.apply_rep s114 v115 v116 _ _ hinv114 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s115, hinv115, h_v117⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 h_v109 dropping h_v115 h_v116 hinv114 s114 v115 v116
  store_step with Store.apply_rep s115 v109 v117 _ _ hinv115 h64 h_v109 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s116, hinv116, h_v118⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v108 dropping h_v109 h_v117 hinv115 s115 v109 v117
  store_step with Store.apply_rep s116 v108 v118 _ _ hinv116 h64 h_v108 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s117, hinv117, h_v119⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v108 h_v118 hinv116 s116 v108 v118
  store_step with CtorSpec.eo__2b.constant s117 hinv117 h64 as ⟨v120, s118, hinv118, h_v120⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping hinv117 s117
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s118 32#u32 (-32) (by scalar_tac) hinv118 h64 as ⟨v121, s119, hinv119, h_v121⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v120 dropping hinv118 s118
  store_step with Store.apply_rep s119 v120 v121 _ _ hinv119 h64 h_v120 h_v121 (by ns_tac) (by ns_tac) as ⟨v122, s120, hinv120, h_v122⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v120 h_v121 hinv119 s119 v120 v121
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s120 0#u32 (0) (by scalar_tac) hinv120 h64 as ⟨v123, s121, hinv121, h_v123⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 h_v122 dropping hinv120 s120
  store_step with Store.apply_rep s121 v122 v123 _ _ hinv121 h64 h_v122 h_v123 (by ns_tac) (by ns_tac) as ⟨v124, s122, hinv122, h_v124⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 h_v119 dropping h_v122 h_v123 hinv121 s121 v122 v123
  store_step with Store.apply_rep s122 v119 v124 _ _ hinv122 h64 h_v119 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s123, hinv123, h_v125⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v107 dropping h_v119 h_v124 hinv122 s122 v119 v124
  store_step with Store.apply_rep s123 v107 v125 _ _ hinv123 h64 h_v107 h_v125 (by ns_tac) (by ns_tac) as ⟨v126, s124, hinv124, h_v126⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v107 h_v125 hinv123 s123 v107 v125
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s124 hinv124 h64 as ⟨v127, s125, hinv125, h_v127⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping hinv124 s124
  store_step with CtorSpec.eo_str_2esubstr.constant s125 hinv125 h64 as ⟨v128, s126, hinv126, h_v128⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping hinv125 s125
  store_step with Store.apply_rep s126 v128 v2 _ _ hinv126 h64 h_v128 h_v2 (by ns_tac) (by ns_tac) as ⟨v129, s127, hinv127, h_v129⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v128 h_v2 hinv126 s126 v128 v2
  step as ⟨e_v130, he_v130⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s127 _ _ rfl hinv127 h64 as ⟨v130, s128, hinv128, h_v130⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping hinv127 s127
  replace h_v130 := Represents.rep_of_eq h_v130 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v130]; decide)
  store_step with CtorSpec.eo_Int.constant s128 hinv128 h64 as ⟨v131, s129, hinv129, h_v131⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 h_v130 dropping he_v130 hinv128 e_v130 s128
  step as ⟨e_v132, he_v132⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s129 e_v132 (by rw [he_v132]; rfl) h_v130 h_v131 hinv129 h64 as ⟨v132, s130, hinv130, h_v132⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v129 dropping h_v130 h_v131 he_v132 hinv129 e_v132 s129 v130 v131
  store_step with Store.apply_rep s130 v129 v132 _ _ hinv130 h64 h_v129 h_v132 (by ns_tac) (by ns_tac) as ⟨v133, s131, hinv131, h_v133⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v129 h_v132 hinv130 s130 v129 v132
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s131 1#u32 (1) (by scalar_tac) hinv131 h64 as ⟨v134, s132, hinv132, h_v134⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 h_v133 dropping hinv131 s131
  store_step with Store.apply_rep s132 v133 v134 _ _ hinv132 h64 h_v133 h_v134 (by ns_tac) (by ns_tac) as ⟨v135, s133, hinv133, h_v135⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 h_v127 dropping h_v133 h_v134 hinv132 s132 v133 v134
  store_step with Store.apply_rep s133 v127 v135 _ _ hinv133 h64 h_v127 h_v135 (by ns_tac) (by ns_tac) as ⟨v136, s134, hinv134, h_v136⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 h_v126 dropping h_v127 h_v135 hinv133 s133 v127 v135
  store_step with Store.apply_rep s134 v126 v136 _ _ hinv134 h64 h_v126 h_v136 (by ns_tac) (by ns_tac) as ⟨v137, s135, hinv135, h_v137⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v70 dropping h_v126 h_v136 hinv134 s134 v126 v136
  store_step with Store.apply_rep s135 v70 v137 _ _ hinv135 h64 h_v70 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s136, hinv136, h_v138⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v137 h_v70 hinv135 s135 v137 v70
  store_step with Store.apply_rep s136 v54 v138 _ _ hinv136 h64 h_v54 h_v138 (by ns_tac) (by ns_tac) as ⟨v139, s137, hinv137, h_v139⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v138 h_v54 hinv136 s136 v138 v54
  store_step with Store.literal_boolean_spec s137 false hinv137 h64 as ⟨v140, s138, hinv138, h_v140⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v139 dropping hinv137 s137
  store_step with Store.apply_rep s138 v139 v140 _ _ hinv138 h64 h_v139 h_v140 (by ns_tac) (by ns_tac) as ⟨v141, s139, hinv139, h_v141⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v139 h_v140 hinv138 s138 v139 v140
  store_step with Store.apply_rep s139 v53 v141 _ _ hinv139 h64 h_v53 h_v141 (by ns_tac) (by ns_tac) as ⟨v142, s140, hinv140, h_v142⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v141 h_v53 hinv139 s139 v141 v53
  store_step with Store.apply_rep s140 v37 v142 _ _ hinv140 h64 h_v37 h_v142 (by ns_tac) (by ns_tac) as ⟨v143, s141, hinv141, h_v143⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v142 h_v37 hinv140 s140 v142 v37
  store_step with Store.apply_rep s141 v26 v143 _ _ hinv141 h64 h_v26 h_v143 (by ns_tac) (by ns_tac) as ⟨v144, s142, hinv142, h_v144⟩ growing hG carrying h_v16 h_v17 dropping h_v143 h_v26 hinv141 s141 v143 v26
  store_step with Store.apply_rep s142 v17 v144 _ _ hinv142 h64 h_v17 h_v144 (by ns_tac) (by ns_tac) as ⟨v145, s143, hinv143, h_v145⟩ growing hG carrying h_v16 dropping h_v144 h_v17 hinv142 s142 v144 v17
  store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v146, s144, hinv144, h_v146⟩ growing hG carrying h_v16 h_v145 dropping hinv143 s143
  store_step with Store.apply_rep s144 v145 v146 _ _ hinv144 h64 h_v145 h_v146 (by ns_tac) (by ns_tac) as ⟨v147, s145, hinv145, h_v147⟩ growing hG carrying h_v16 dropping h_v145 h_v146 hinv144 s144 v145 v146
  store_step with Store.apply_rep s145 v16 v147 _ _ hinv145 h64 h_v16 h_v147 (by ns_tac) (by ns_tac) as ⟨v148, s146, hinv146, h_v148⟩ growing hG carrying dropping h_v147 h_v16 hinv145 s145 v147 v16
  case_done hinv146 hG with h_v148 in EoCases.__str_reduction_pred.case_14 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 2940000 in
theorem case_15_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_15_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_reduction_pred.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_reduction_pred.case_15
  store_step with CtorSpec.eo_str_2erev.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_reduction_pred.case_15
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv4 s4 v6
  store_step with Store.apply_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v7 hinv5 s5 v5 v7
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v4 h_v8 dropping hinv6 s6
  store_step with CtorSpec.eo__40purify.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping hinv7 s7
  store_step with CtorSpec.eo_str_2erev.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping hinv8 s8
  store_step with Store.apply_rep s9 v11 v2 _ _ hinv9 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 h_v10 dropping h_v11 hinv9 s9 v11
  store_step with Store.apply_rep s10 v10 v12 _ _ hinv10 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v4 h_v8 h_v9 dropping h_v10 h_v12 hinv10 s10 v10 v12
  store_step with Store.apply_rep s11 v9 v13 _ _ hinv11 h64 h_v9 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 h_v4 h_v8 dropping h_v13 h_v9 hinv11 s11 v13 v9
  store_step with Store.apply_rep s12 v8 v14 _ _ hinv12 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 h_v8 hinv12 s12 v14 v8
  store_step with Store.apply_rep s13 v4 v15 _ _ hinv13 h64 h_v4 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_v2 dropping h_v15 h_v4 hinv13 s13 v15 v4
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv14 s14
  store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv15 s15
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s16 hinv16 h64 as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv16 s16
  step as ⟨e_v20, he_v20⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s17 _ _ rfl hinv17 h64 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping hinv17 s17
  replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v20]; decide)
  store_step with CtorSpec.eo_Int.constant s18 hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 h_v20 dropping he_v20 hinv18 e_v20 s18
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v19 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  store_step with Store.apply_rep s20 v19 v22 _ _ hinv20 h64 h_v19 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s21, hinv21, h_v23⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v19 h_v22 hinv20 s20 v19 v22
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s21 hinv21 h64 as ⟨v24, s22, hinv22, h_v24⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 h_v23 dropping hinv21 s21
  store_step with Store.apply_rep s22 v23 v24 _ _ hinv22 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s23, hinv23, h_v25⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping h_v23 h_v24 hinv22 s22 v23 v24
  store_step with Store.apply_rep s23 v18 v25 _ _ hinv23 h64 h_v18 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s24, hinv24, h_v26⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v25 hinv23 s23 v18 v25
  store_step with CtorSpec.eo_or.constant s24 hinv24 h64 as ⟨v27, s25, hinv25, h_v27⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping hinv24 s24
  store_step with CtorSpec.eo_not.constant s25 hinv25 h64 as ⟨v28, s26, hinv26, h_v28⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping hinv25 s25
  store_step with CtorSpec.eo__3e_3d.constant s26 hinv26 h64 as ⟨v29, s27, hinv27, h_v29⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping hinv26 s26
  step as ⟨e_v30, he_v30⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s27 _ _ rfl hinv27 h64 as ⟨v30, s28, hinv28, h_v30⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping hinv27 s27
  replace h_v30 := Represents.rep_of_eq h_v30 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v30]; decide)
  store_step with CtorSpec.eo_Int.constant s28 hinv28 h64 as ⟨v31, s29, hinv29, h_v31⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 h_v30 dropping he_v30 hinv28 e_v30 s28
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s29 e_v32 (by rw [he_v32]; rfl) h_v30 h_v31 hinv29 h64 as ⟨v32, s30, hinv30, h_v32⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v29 dropping h_v30 h_v31 he_v32 hinv29 e_v32 s29 v30 v31
  store_step with Store.apply_rep s30 v29 v32 _ _ hinv30 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s31, hinv31, h_v33⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v29 h_v32 hinv30 s30 v29 v32
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by scalar_tac) hinv31 h64 as ⟨v34, s32, hinv32, h_v34⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 h_v33 dropping hinv31 s31
  store_step with Store.apply_rep s32 v33 v34 _ _ hinv32 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s33, hinv33, h_v35⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 h_v28 dropping h_v33 h_v34 hinv32 s32 v33 v34
  store_step with Store.apply_rep s33 v28 v35 _ _ hinv33 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s34, hinv34, h_v36⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v27 dropping h_v28 h_v35 hinv33 s33 v28 v35
  store_step with Store.apply_rep s34 v27 v36 _ _ hinv34 h64 h_v27 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s35, hinv35, h_v37⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 dropping h_v27 h_v36 hinv34 s34 v27 v36
  store_step with CtorSpec.eo_or.constant s35 hinv35 h64 as ⟨v38, s36, hinv36, h_v38⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping hinv35 s35
  store_step with CtorSpec.eo_not.constant s36 hinv36 h64 as ⟨v39, s37, hinv37, h_v39⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping hinv36 s36
  store_step with CtorSpec.eo__3c.constant s37 hinv37 h64 as ⟨v40, s38, hinv38, h_v40⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping hinv37 s37
  step as ⟨e_v41, he_v41⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s38 _ _ rfl hinv38 h64 as ⟨v41, s39, hinv39, h_v41⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping hinv38 s38
  replace h_v41 := Represents.rep_of_eq h_v41 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v41]; decide)
  store_step with CtorSpec.eo_Int.constant s39 hinv39 h64 as ⟨v42, s40, hinv40, h_v42⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 h_v41 dropping he_v41 hinv39 e_v41 s39
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s40 e_v43 (by rw [he_v43]; rfl) h_v41 h_v42 hinv40 h64 as ⟨v43, s41, hinv41, h_v43⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v42 he_v43 hinv40 e_v43 s40 v41 v42
  store_step with Store.apply_rep s41 v40 v43 _ _ hinv41 h64 h_v40 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s42, hinv42, h_v44⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v40 h_v43 hinv41 s41 v40 v43
  store_step with CtorSpec.eo_str_2elen.constant s42 hinv42 h64 as ⟨v45, s43, hinv43, h_v45⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping hinv42 s42
  store_step with CtorSpec.eo__40purify.constant s43 hinv43 h64 as ⟨v46, s44, hinv44, h_v46⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping hinv43 s43
  store_step with CtorSpec.eo_str_2erev.constant s44 hinv44 h64 as ⟨v47, s45, hinv45, h_v47⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping hinv44 s44
  store_step with Store.apply_rep s45 v47 v2 _ _ hinv45 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s46, hinv46, h_v48⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 h_v46 dropping h_v47 hinv45 s45 v47
  store_step with Store.apply_rep s46 v46 v48 _ _ hinv46 h64 h_v46 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s47, hinv47, h_v49⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 h_v45 dropping h_v46 h_v48 hinv46 s46 v46 v48
  store_step with Store.apply_rep s47 v45 v49 _ _ hinv47 h64 h_v45 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s48, hinv48, h_v50⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 h_v44 dropping h_v45 h_v49 hinv47 s47 v45 v49
  store_step with Store.apply_rep s48 v44 v50 _ _ hinv48 h64 h_v44 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s49, hinv49, h_v51⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 h_v39 dropping h_v44 h_v50 hinv48 s48 v44 v50
  store_step with Store.apply_rep s49 v39 v51 _ _ hinv49 h64 h_v39 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s50, hinv50, h_v52⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v38 dropping h_v39 h_v51 hinv49 s49 v39 v51
  store_step with Store.apply_rep s50 v38 v52 _ _ hinv50 h64 h_v38 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s51, hinv51, h_v53⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 dropping h_v38 h_v52 hinv50 s50 v38 v52
  store_step with CtorSpec.eo_or.constant s51 hinv51 h64 as ⟨v54, s52, hinv52, h_v54⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 dropping hinv51 s51
  store_step with CtorSpec.eo__3d.constant s52 hinv52 h64 as ⟨v55, s53, hinv53, h_v55⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping hinv52 s52
  store_step with CtorSpec.eo_str_2esubstr.constant s53 hinv53 h64 as ⟨v56, s54, hinv54, h_v56⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping hinv53 s53
  store_step with CtorSpec.eo__40purify.constant s54 hinv54 h64 as ⟨v57, s55, hinv55, h_v57⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv54 s54
  store_step with CtorSpec.eo_str_2erev.constant s55 hinv55 h64 as ⟨v58, s56, hinv56, h_v58⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv55 s55
  store_step with Store.apply_rep s56 v58 v2 _ _ hinv56 h64 h_v58 h_v2 (by ns_tac) (by ns_tac) as ⟨v59, s57, hinv57, h_v59⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_v58 hinv56 s56 v58
  store_step with Store.apply_rep s57 v57 v59 _ _ hinv57 h64 h_v57 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s58, hinv58, h_v60⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v59 hinv57 s57 v57 v59
  store_step with Store.apply_rep s58 v56 v60 _ _ hinv58 h64 h_v56 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s59, hinv59, h_v61⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v60 hinv58 s58 v56 v60
  step as ⟨e_v62, he_v62⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s59 _ _ rfl hinv59 h64 as ⟨v62, s60, hinv60, h_v62⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 dropping hinv59 s59
  replace h_v62 := Represents.rep_of_eq h_v62 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v62]; decide)
  store_step with CtorSpec.eo_Int.constant s60 hinv60 h64 as ⟨v63, s61, hinv61, h_v63⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 h_v62 dropping he_v62 hinv60 e_v62 s60
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s61 e_v64 (by rw [he_v64]; rfl) h_v62 h_v63 hinv61 h64 as ⟨v64, s62, hinv62, h_v64⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v61 dropping h_v62 h_v63 he_v64 hinv61 e_v64 s61 v62 v63
  store_step with Store.apply_rep s62 v61 v64 _ _ hinv62 h64 h_v61 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s63, hinv63, h_v65⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v61 h_v64 hinv62 s62 v61 v64
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s63 1#u32 (1) (by scalar_tac) hinv63 h64 as ⟨v66, s64, hinv64, h_v66⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 h_v65 dropping hinv63 s63
  store_step with Store.apply_rep s64 v65 v66 _ _ hinv64 h64 h_v65 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s65, hinv65, h_v67⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v55 dropping h_v65 h_v66 hinv64 s64 v65 v66
  store_step with Store.apply_rep s65 v55 v67 _ _ hinv65 h64 h_v55 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s66, hinv66, h_v68⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v55 h_v67 hinv65 s65 v55 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s66 hinv66 h64 as ⟨v69, s67, hinv67, h_v69⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping hinv66 s66
  store_step with Store.apply_rep s67 v69 v2 _ _ hinv67 h64 h_v69 h_v2 (by ns_tac) (by ns_tac) as ⟨v70, s68, hinv68, h_v70⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v69 hinv67 s67 v69
  store_step with CtorSpec.eo__2d.constant s68 hinv68 h64 as ⟨v71, s69, hinv69, h_v71⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping hinv68 s68
  store_step with CtorSpec.eo_str_2elen.constant s69 hinv69 h64 as ⟨v72, s70, hinv70, h_v72⟩ growing hG carrying h_v2 h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v71 dropping hinv69 s69
  store_step with Store.apply_rep s70 v72 v2 _ _ hinv70 h64 h_v72 h_v2 (by ns_tac) (by ns_tac) as ⟨v73, s71, hinv71, h_v73⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v71 dropping h_v2 h_v72 hinv70 s70 v2 v72
  store_step with Store.apply_rep s71 v71 v73 _ _ hinv71 h64 h_v71 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s72, hinv72, h_v74⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping h_v71 h_v73 hinv71 s71 v71 v73
  store_step with CtorSpec.eo__2b.constant s72 hinv72 h64 as ⟨v75, s73, hinv73, h_v75⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping hinv72 s72
  step as ⟨e_v76, he_v76⟩
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s73 _ _ rfl hinv73 h64 as ⟨v76, s74, hinv74, h_v76⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 dropping hinv73 s73
  replace h_v76 := Represents.rep_of_eq h_v76 (y := Eo.Term.String (SmtEval.native_string_lit "@var.str_index")) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, he_v76]; decide)
  store_step with CtorSpec.eo_Int.constant s74 hinv74 h64 as ⟨v77, s75, hinv75, h_v77⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 h_v76 dropping he_v76 hinv74 e_v76 s74
  step as ⟨e_v78, he_v78⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s75 e_v78 (by rw [he_v78]; rfl) h_v76 h_v77 hinv75 h64 as ⟨v78, s76, hinv76, h_v78⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v75 dropping h_v76 h_v77 he_v78 hinv75 e_v78 s75 v76 v77
  store_step with Store.apply_rep s76 v75 v78 _ _ hinv76 h64 h_v75 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s77, hinv77, h_v79⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping h_v75 h_v78 hinv76 s76 v75 v78
  store_step with CtorSpec.eo__2b.constant s77 hinv77 h64 as ⟨v80, s78, hinv78, h_v80⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping hinv77 s77
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s78 1#u32 (1) (by scalar_tac) hinv78 h64 as ⟨v81, s79, hinv79, h_v81⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 h_v80 dropping hinv78 s78
  store_step with Store.apply_rep s79 v80 v81 _ _ hinv79 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s80, hinv80, h_v82⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping h_v80 h_v81 hinv79 s79 v80 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 0#u32 (0) (by scalar_tac) hinv80 h64 as ⟨v83, s81, hinv81, h_v83⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 h_v82 dropping hinv80 s80
  store_step with Store.apply_rep s81 v82 v83 _ _ hinv81 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s82, hinv82, h_v84⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 h_v79 dropping h_v82 h_v83 hinv81 s81 v82 v83
  store_step with Store.apply_rep s82 v79 v84 _ _ hinv82 h64 h_v79 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s83, hinv83, h_v85⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 h_v74 dropping h_v79 h_v84 hinv82 s82 v79 v84
  store_step with Store.apply_rep s83 v74 v85 _ _ hinv83 h64 h_v74 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s84, hinv84, h_v86⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v70 dropping h_v74 h_v85 hinv83 s83 v74 v85
  store_step with Store.apply_rep s84 v70 v86 _ _ hinv84 h64 h_v70 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s85, hinv85, h_v87⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v70 h_v86 hinv84 s84 v70 v86
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s85 1#u32 (1) (by scalar_tac) hinv85 h64 as ⟨v88, s86, hinv86, h_v88⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 h_v87 dropping hinv85 s85
  store_step with Store.apply_rep s86 v87 v88 _ _ hinv86 h64 h_v87 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s87, hinv87, h_v89⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 h_v68 dropping h_v87 h_v88 hinv86 s86 v87 v88
  store_step with Store.apply_rep s87 v68 v89 _ _ hinv87 h64 h_v68 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s88, hinv88, h_v90⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v54 dropping h_v68 h_v89 hinv87 s87 v68 v89
  store_step with Store.apply_rep s88 v54 v90 _ _ hinv88 h64 h_v54 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s89, hinv89, h_v91⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v54 h_v90 hinv88 s88 v54 v90
  store_step with Store.literal_boolean_spec s89 false hinv89 h64 as ⟨v92, s90, hinv90, h_v92⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 h_v91 dropping hinv89 s89
  store_step with Store.apply_rep s90 v91 v92 _ _ hinv90 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s91, hinv91, h_v93⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 h_v53 dropping h_v91 h_v92 hinv90 s90 v91 v92
  store_step with Store.apply_rep s91 v53 v93 _ _ hinv91 h64 h_v53 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s92, hinv92, h_v94⟩ growing hG carrying h_v16 h_v17 h_v26 h_v37 dropping h_v53 h_v93 hinv91 s91 v53 v93
  store_step with Store.apply_rep s92 v37 v94 _ _ hinv92 h64 h_v37 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s93, hinv93, h_v95⟩ growing hG carrying h_v16 h_v17 h_v26 dropping h_v37 h_v94 hinv92 s92 v37 v94
  store_step with Store.apply_rep s93 v26 v95 _ _ hinv93 h64 h_v26 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s94, hinv94, h_v96⟩ growing hG carrying h_v16 h_v17 dropping h_v26 h_v95 hinv93 s93 v26 v95
  store_step with Store.apply_rep s94 v17 v96 _ _ hinv94 h64 h_v17 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s95, hinv95, h_v97⟩ growing hG carrying h_v16 dropping h_v17 h_v96 hinv94 s94 v17 v96
  store_step with Store.literal_boolean_spec s95 true hinv95 h64 as ⟨v98, s96, hinv96, h_v98⟩ growing hG carrying h_v16 h_v97 dropping hinv95 s95
  store_step with Store.apply_rep s96 v97 v98 _ _ hinv96 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s97, hinv97, h_v99⟩ growing hG carrying h_v16 dropping h_v97 h_v98 hinv96 s96 v97 v98
  store_step with Store.apply_rep s97 v16 v99 _ _ hinv97 h64 h_v16 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s98, hinv98, h_v100⟩ growing hG carrying dropping h_v16 h_v99 hinv97 s97 v16 v99
  case_done hinv98 hG with h_v100 in EoCases.__str_reduction_pred.case_15 using hn_a0 hn_v1 hn_v2

theorem cases_0_0_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_0 x_a0 = none ∧ EoCases.__str_reduction_pred.case_1 x_a0 = none ∧ EoCases.__str_reduction_pred.case_2 x_a0 = none ∧ EoCases.__str_reduction_pred.case_3 x_a0 = none ∧ EoCases.__str_reduction_pred.case_4 x_a0 = none ∧ EoCases.__str_reduction_pred.case_5 x_a0 = none ∧ EoCases.__str_reduction_pred.case_6 x_a0 = none ∧ EoCases.__str_reduction_pred.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_0 x_a0] ++ [EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0] ++ [EoCases.__str_reduction_pred.case_1 x_a0] ++ [EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24str_5freduction_5fpred_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0] ++ [EoCases.__str_reduction_pred.case_2 x_a0] ++ [EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24str_5freduction_5fpred_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0] ++ [EoCases.__str_reduction_pred.case_3 x_a0] ++ [EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_step with case_4_eo__24str_5freduction_5fpred_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0] ++ [EoCases.__str_reduction_pred.case_4 x_a0] ++ [EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with case_5_eo__24str_5freduction_5fpred_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0] ++ [EoCases.__str_reduction_pred.case_5 x_a0] ++ [EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with case_6_eo__24str_5freduction_5fpred_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0] ++ [EoCases.__str_reduction_pred.case_6 x_a0] ++ [EoCases.__str_reduction_pred.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with case_7_eo__24str_5freduction_5fpred_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0] ++ [EoCases.__str_reduction_pred.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_reduction_pred.case_8 x_a0 = none ∧ EoCases.__str_reduction_pred.case_9 x_a0 = none ∧ EoCases.__str_reduction_pred.case_10 x_a0 = none ∧ EoCases.__str_reduction_pred.case_11 x_a0 = none ∧ EoCases.__str_reduction_pred.case_12 x_a0 = none ∧ EoCases.__str_reduction_pred.case_13 x_a0 = none ∧ EoCases.__str_reduction_pred.case_14 x_a0 = none ∧ EoCases.__str_reduction_pred.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_8 x_a0] ++ [EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with case_9_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0] ++ [EoCases.__str_reduction_pred.case_9 x_a0] ++ [EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with case_10_eo__24str_5freduction_5fpred_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0] ++ [EoCases.__str_reduction_pred.case_10 x_a0] ++ [EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with case_11_eo__24str_5freduction_5fpred_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0] ++ [EoCases.__str_reduction_pred.case_11 x_a0] ++ [EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_step with case_12_eo__24str_5freduction_5fpred_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0] ++ [EoCases.__str_reduction_pred.case_12 x_a0] ++ [EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11
  group_step with case_13_eo__24str_5freduction_5fpred_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0] ++ [EoCases.__str_reduction_pred.case_13 x_a0] ++ [EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with case_14_eo__24str_5freduction_5fpred_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0] ++ [EoCases.__str_reduction_pred.case_14 x_a0] ++ [EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with case_15_eo__24str_5freduction_5fpred_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0] ++ [EoCases.__str_reduction_pred.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

/-- logos's `__str_reduction_pred` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5freduction_5fpred.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __str_reduction_pred x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __str_reduction_pred
  unfold EoCases.__str_reduction_pred.case_0 EoCases.__str_reduction_pred.case_1 EoCases.__str_reduction_pred.case_2 EoCases.__str_reduction_pred.case_3 EoCases.__str_reduction_pred.case_4 EoCases.__str_reduction_pred.case_5 EoCases.__str_reduction_pred.case_6 EoCases.__str_reduction_pred.case_7 EoCases.__str_reduction_pred.case_8 EoCases.__str_reduction_pred.case_9 EoCases.__str_reduction_pred.case_10 EoCases.__str_reduction_pred.case_11 EoCases.__str_reduction_pred.case_12 EoCases.__str_reduction_pred.case_13 EoCases.__str_reduction_pred.case_14 EoCases.__str_reduction_pred.case_15
  logos_eq

theorem body_eo__24str_5freduction_5fpred_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24str_5freduction_5fpred s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_reduction_pred x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5freduction_5fpred.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24str_5freduction_5fpred
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24str_5freduction_5fpred_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [] ++ [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] ++ [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0
  body_group_step with cases_0_1_eo__24str_5freduction_5fpred_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0, EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] = [EoCases.__str_reduction_pred.case_0 x_a0, EoCases.__str_reduction_pred.case_1 x_a0, EoCases.__str_reduction_pred.case_2 x_a0, EoCases.__str_reduction_pred.case_3 x_a0, EoCases.__str_reduction_pred.case_4 x_a0, EoCases.__str_reduction_pred.case_5 x_a0, EoCases.__str_reduction_pred.case_6 x_a0, EoCases.__str_reduction_pred.case_7 x_a0] ++ [EoCases.__str_reduction_pred.case_8 x_a0, EoCases.__str_reduction_pred.case_9 x_a0, EoCases.__str_reduction_pred.case_10 x_a0, EoCases.__str_reduction_pred.case_11 x_a0, EoCases.__str_reduction_pred.case_12 x_a0, EoCases.__str_reduction_pred.case_13 x_a0, EoCases.__str_reduction_pred.case_14 x_a0, EoCases.__str_reduction_pred.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 in EoCases.__str_reduction_pred.case_0 EoCases.__str_reduction_pred.case_1 EoCases.__str_reduction_pred.case_2 EoCases.__str_reduction_pred.case_3 EoCases.__str_reduction_pred.case_4 EoCases.__str_reduction_pred.case_5 EoCases.__str_reduction_pred.case_6 EoCases.__str_reduction_pred.case_7 EoCases.__str_reduction_pred.case_8 EoCases.__str_reduction_pred.case_9 EoCases.__str_reduction_pred.case_10 EoCases.__str_reduction_pred.case_11 EoCases.__str_reduction_pred.case_12 EoCases.__str_reduction_pred.case_13 EoCases.__str_reduction_pred.case_14 EoCases.__str_reduction_pred.case_15

theorem eo__24str_5freduction_5fpred_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5freduction_5fpred.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24str_5freduction_5fpred
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5freduction_5fpred s1 a0) (fun s' t => Represents.rep s' t (__str_reduction_pred x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5freduction_5fpred_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
