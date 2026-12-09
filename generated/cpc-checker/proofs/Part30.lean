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

set_option maxHeartbeats 2730000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_srem_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_srem_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_srem_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v11 h_v20 hinv4 s4 v11 v20
  store_step with CtorSpec.eo_bvsrem.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v22 hinv6 s6 v22
  store_step with Store.apply_rep s7 v23 a1 _ _ hinv7 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v21 v24 _ _ hinv8 h64 h_v21 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v24 hinv8 s8 v21 v24
  store_step with CtorSpec.eo_ite.constant s9 hinv9 h64 as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping hinv9 s9
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping hinv10 s10
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo_extract.construct s11 e_v28 (by rw [he_v28]; rfl) h_a2 h_a2 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 dropping he_v28 hinv11 e_v28 s11
  store_step with Store.apply_rep s12 v28 a0 _ _ hinv12 h64 h_v28 h_a0 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 dropping h_v28 hinv12 s12 v28
  store_step with Store.apply_rep s13 v27 v29 _ _ hinv13 h64 h_v27 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping h_v27 h_v29 hinv13 s13 v27 v29
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 1#u32 (1) (by rfl) hinv14 h64 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v30 dropping hinv14 s14
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s15 e_v32 (by rw [he_v32]; rfl) h_v31 hinv15 h64 as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v30 dropping h_v31 he_v32 hinv15 e_v32 s15 v31
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s16 1#u32 (1) (by rfl) hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v30 h_v32 dropping hinv16 s16
  store_step with Store.apply_rep s17 v32 v33 _ _ hinv17 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v30 dropping h_v32 h_v33 hinv17 s17 v32 v33
  store_step with Store.apply_rep s18 v30 v34 _ _ hinv18 h64 h_v30 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping h_v30 h_v34 hinv18 s18 v30 v34
  store_step with Store.apply_rep s19 v26 v35 _ _ hinv19 h64 h_v26 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping h_v26 h_v35 hinv19 s19 v26 v35
  store_step with CtorSpec.eo_bvneg.constant s20 hinv20 h64 as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 dropping hinv20 s20
  store_step with CtorSpec.eo_bvurem.constant s21 hinv21 h64 as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 dropping hinv21 s21
  store_step with CtorSpec.eo_ite.constant s22 hinv22 h64 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 dropping hinv22 s22
  store_step with CtorSpec.eo__3d.constant s23 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 dropping hinv23 s23
  step as ⟨e_v41, he_v41⟩
  store_step with CtorSpec.eo_extract.construct s24 e_v41 (by rw [he_v41]; rfl) h_a2 h_a2 hinv24 h64 as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v40 dropping he_v41 hinv24 e_v41 s24
  store_step with Store.apply_rep s25 v41 a0 _ _ hinv25 h64 h_v41 h_a0 (by ns_tac) (by ns_tac) as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v40 dropping h_v41 hinv25 s25 v41
  store_step with Store.apply_rep s26 v40 v42 _ _ hinv26 h64 h_v40 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 dropping h_v40 h_v42 hinv26 s26 v40 v42
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by rfl) hinv27 h64 as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v43 dropping hinv27 s27
  step as ⟨e_v45, he_v45⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s28 e_v45 (by rw [he_v45]; rfl) h_v44 hinv28 h64 as ⟨v45, s29, hinv29, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v43 dropping h_v44 he_v45 hinv28 e_v45 s28 v44
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 1#u32 (1) (by rfl) hinv29 h64 as ⟨v46, s30, hinv30, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v43 h_v45 dropping hinv29 s29
  store_step with Store.apply_rep s30 v45 v46 _ _ hinv30 h64 h_v45 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s31, hinv31, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 h_v43 dropping h_v45 h_v46 hinv30 s30 v45 v46
  store_step with Store.apply_rep s31 v43 v47 _ _ hinv31 h64 h_v43 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s32, hinv32, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v39 dropping h_v43 h_v47 hinv31 s31 v43 v47
  store_step with Store.apply_rep s32 v39 v48 _ _ hinv32 h64 h_v39 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s33, hinv33, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 dropping h_v39 h_v48 hinv32 s32 v39 v48
  store_step with CtorSpec.eo_bvneg.constant s33 hinv33 h64 as ⟨v50, s34, hinv34, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v49 dropping hinv33 s33
  store_step with Store.apply_rep s34 v50 a0 _ _ hinv34 h64 h_v50 h_a0 (by ns_tac) (by ns_tac) as ⟨v51, s35, hinv35, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 h_v49 dropping h_v50 hinv34 s34 v50
  store_step with Store.apply_rep s35 v49 v51 _ _ hinv35 h64 h_v49 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s36, hinv36, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 dropping h_v49 h_v51 hinv35 s35 v49 v51
  store_step with Store.apply_rep s36 v52 a0 _ _ hinv36 h64 h_v52 h_a0 (by ns_tac) (by ns_tac) as ⟨v53, s37, hinv37, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v38 dropping h_v52 hinv36 s36 v52
  store_step with Store.apply_rep s37 v38 v53 _ _ hinv37 h64 h_v38 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s38, hinv38, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 dropping h_v38 h_v53 hinv37 s37 v38 v53
  store_step with CtorSpec.eo_ite.constant s38 hinv38 h64 as ⟨v55, s39, hinv39, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 dropping hinv38 s38
  store_step with CtorSpec.eo__3d.constant s39 hinv39 h64 as ⟨v56, s40, hinv40, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 dropping hinv39 s39
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo_extract.construct s40 e_v57 (by rw [he_v57]; rfl) h_a2 h_a2 hinv40 h64 as ⟨v57, s41, hinv41, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v56 dropping he_v57 hinv40 e_v57 s40
  store_step with Store.apply_rep s41 v57 a1 _ _ hinv41 h64 h_v57 h_a1 (by ns_tac) (by ns_tac) as ⟨v58, s42, hinv42, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v56 dropping h_v57 hinv41 s41 v57
  store_step with Store.apply_rep s42 v56 v58 _ _ hinv42 h64 h_v56 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s43, hinv43, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 dropping h_v56 h_v58 hinv42 s42 v56 v58
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s43 1#u32 (1) (by rfl) hinv43 h64 as ⟨v60, s44, hinv44, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v59 dropping hinv43 s43
  step as ⟨e_v61, he_v61⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s44 e_v61 (by rw [he_v61]; rfl) h_v60 hinv44 h64 as ⟨v61, s45, hinv45, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v59 dropping h_v60 he_v61 hinv44 e_v61 s44 v60
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s45 1#u32 (1) (by rfl) hinv45 h64 as ⟨v62, s46, hinv46, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v59 h_v61 dropping hinv45 s45
  store_step with Store.apply_rep s46 v61 v62 _ _ hinv46 h64 h_v61 h_v62 (by ns_tac) (by ns_tac) as ⟨v63, s47, hinv47, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 h_v59 dropping h_v61 h_v62 hinv46 s46 v61 v62
  store_step with Store.apply_rep s47 v59 v63 _ _ hinv47 h64 h_v59 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s48, hinv48, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v55 dropping h_v59 h_v63 hinv47 s47 v59 v63
  store_step with Store.apply_rep s48 v55 v64 _ _ hinv48 h64 h_v55 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s49, hinv49, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 dropping h_v55 h_v64 hinv48 s48 v55 v64
  store_step with CtorSpec.eo_bvneg.constant s49 hinv49 h64 as ⟨v66, s50, hinv50, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v65 dropping hinv49 s49
  store_step with Store.apply_rep s50 v66 a1 _ _ hinv50 h64 h_v66 h_a1 (by ns_tac) (by ns_tac) as ⟨v67, s51, hinv51, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 h_v65 dropping h_v66 hinv50 s50 v66
  store_step with Store.apply_rep s51 v65 v67 _ _ hinv51 h64 h_v65 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s52, hinv52, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 dropping h_v65 h_v67 hinv51 s51 v65 v67
  store_step with Store.apply_rep s52 v68 a1 _ _ hinv52 h64 h_v68 h_a1 (by ns_tac) (by ns_tac) as ⟨v69, s53, hinv53, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 h_v54 dropping h_v68 hinv52 s52 v68
  store_step with Store.apply_rep s53 v54 v69 _ _ hinv53 h64 h_v54 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s54, hinv54, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 h_v37 dropping h_v54 h_v69 hinv53 s53 v54 v69
  store_step with Store.apply_rep s54 v37 v70 _ _ hinv54 h64 h_v37 h_v70 (by ns_tac) (by ns_tac) as ⟨v71, s55, hinv55, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v36 dropping h_v37 h_v70 hinv54 s54 v37 v70
  store_step with Store.apply_rep s55 v36 v71 _ _ hinv55 h64 h_v36 h_v71 (by ns_tac) (by ns_tac) as ⟨v72, s56, hinv56, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping h_v36 h_v71 hinv55 s55 v36 v71
  store_step with CtorSpec.eo_bvurem.constant s56 hinv56 h64 as ⟨v73, s57, hinv57, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 dropping hinv56 s56
  store_step with CtorSpec.eo_ite.constant s57 hinv57 h64 as ⟨v74, s58, hinv58, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 dropping hinv57 s57
  store_step with CtorSpec.eo__3d.constant s58 hinv58 h64 as ⟨v75, s59, hinv59, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 dropping hinv58 s58
  step as ⟨e_v76, he_v76⟩
  store_step with CtorSpec.eo_extract.construct s59 e_v76 (by rw [he_v76]; rfl) h_a2 h_a2 hinv59 h64 as ⟨v76, s60, hinv60, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v75 dropping he_v76 hinv59 e_v76 s59
  store_step with Store.apply_rep s60 v76 a0 _ _ hinv60 h64 h_v76 h_a0 (by ns_tac) (by ns_tac) as ⟨v77, s61, hinv61, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v75 dropping h_v76 hinv60 s60 v76
  store_step with Store.apply_rep s61 v75 v77 _ _ hinv61 h64 h_v75 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s62, hinv62, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 dropping h_v75 h_v77 hinv61 s61 v75 v77
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s62 1#u32 (1) (by rfl) hinv62 h64 as ⟨v79, s63, hinv63, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v78 dropping hinv62 s62
  step as ⟨e_v80, he_v80⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s63 e_v80 (by rw [he_v80]; rfl) h_v79 hinv63 h64 as ⟨v80, s64, hinv64, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v78 dropping h_v79 he_v80 hinv63 e_v80 s63 v79
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 1#u32 (1) (by rfl) hinv64 h64 as ⟨v81, s65, hinv65, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v78 h_v80 dropping hinv64 s64
  store_step with Store.apply_rep s65 v80 v81 _ _ hinv65 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s66, hinv66, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 h_v78 dropping h_v80 h_v81 hinv65 s65 v80 v81
  store_step with Store.apply_rep s66 v78 v82 _ _ hinv66 h64 h_v78 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s67, hinv67, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v74 dropping h_v78 h_v82 hinv66 s66 v78 v82
  store_step with Store.apply_rep s67 v74 v83 _ _ hinv67 h64 h_v74 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s68, hinv68, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 dropping h_v74 h_v83 hinv67 s67 v74 v83
  store_step with CtorSpec.eo_bvneg.constant s68 hinv68 h64 as ⟨v85, s69, hinv69, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v84 dropping hinv68 s68
  store_step with Store.apply_rep s69 v85 a0 _ _ hinv69 h64 h_v85 h_a0 (by ns_tac) (by ns_tac) as ⟨v86, s70, hinv70, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 h_v84 dropping h_v85 hinv69 s69 v85
  store_step with Store.apply_rep s70 v84 v86 _ _ hinv70 h64 h_v84 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s71, hinv71, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v72 h_v73 dropping h_v84 h_v86 hinv70 s70 v84 v86
  store_step with Store.apply_rep s71 v87 a0 _ _ hinv71 h64 h_v87 h_a0 (by ns_tac) (by ns_tac) as ⟨v88, s72, hinv72, h_v88⟩ growing hG carrying h_a1 h_a2 h_v25 h_v72 h_v73 dropping h_a0 h_v87 hinv71 s71 v87
  store_step with Store.apply_rep s72 v73 v88 _ _ hinv72 h64 h_v73 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s73, hinv73, h_v89⟩ growing hG carrying h_a1 h_a2 h_v25 h_v72 dropping h_v73 h_v88 hinv72 s72 v73 v88
  store_step with CtorSpec.eo_ite.constant s73 hinv73 h64 as ⟨v90, s74, hinv74, h_v90⟩ growing hG carrying h_a1 h_a2 h_v25 h_v72 h_v89 dropping hinv73 s73
  store_step with CtorSpec.eo__3d.constant s74 hinv74 h64 as ⟨v91, s75, hinv75, h_v91⟩ growing hG carrying h_a1 h_a2 h_v25 h_v72 h_v89 h_v90 dropping hinv74 s74
  step as ⟨e_v92, he_v92⟩
  store_step with CtorSpec.eo_extract.construct s75 e_v92 (by rw [he_v92]; rfl) h_a2 h_a2 hinv75 h64 as ⟨v92, s76, hinv76, h_v92⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v91 dropping h_a2 he_v92 hinv75 e_v92 s75
  store_step with Store.apply_rep s76 v92 a1 _ _ hinv76 h64 h_v92 h_a1 (by ns_tac) (by ns_tac) as ⟨v93, s77, hinv77, h_v93⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v91 dropping h_v92 hinv76 s76 v92
  store_step with Store.apply_rep s77 v91 v93 _ _ hinv77 h64 h_v91 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s78, hinv78, h_v94⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 dropping h_v91 h_v93 hinv77 s77 v91 v93
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s78 1#u32 (1) (by rfl) hinv78 h64 as ⟨v95, s79, hinv79, h_v95⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v94 dropping hinv78 s78
  step as ⟨e_v96, he_v96⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s79 e_v96 (by rw [he_v96]; rfl) h_v95 hinv79 h64 as ⟨v96, s80, hinv80, h_v96⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v94 dropping h_v95 he_v96 hinv79 e_v96 s79 v95
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s80 1#u32 (1) (by rfl) hinv80 h64 as ⟨v97, s81, hinv81, h_v97⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v94 h_v96 dropping hinv80 s80
  store_step with Store.apply_rep s81 v96 v97 _ _ hinv81 h64 h_v96 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s82, hinv82, h_v98⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 h_v94 dropping h_v96 h_v97 hinv81 s81 v96 v97
  store_step with Store.apply_rep s82 v94 v98 _ _ hinv82 h64 h_v94 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s83, hinv83, h_v99⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v90 dropping h_v94 h_v98 hinv82 s82 v94 v98
  store_step with Store.apply_rep s83 v90 v99 _ _ hinv83 h64 h_v90 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s84, hinv84, h_v100⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 dropping h_v90 h_v99 hinv83 s83 v90 v99
  store_step with CtorSpec.eo_bvneg.constant s84 hinv84 h64 as ⟨v101, s85, hinv85, h_v101⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v100 dropping hinv84 s84
  store_step with Store.apply_rep s85 v101 a1 _ _ hinv85 h64 h_v101 h_a1 (by ns_tac) (by ns_tac) as ⟨v102, s86, hinv86, h_v102⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 h_v100 dropping h_v101 hinv85 s85 v101
  store_step with Store.apply_rep s86 v100 v102 _ _ hinv86 h64 h_v100 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s87, hinv87, h_v103⟩ growing hG carrying h_a1 h_v25 h_v72 h_v89 dropping h_v100 h_v102 hinv86 s86 v100 v102
  store_step with Store.apply_rep s87 v103 a1 _ _ hinv87 h64 h_v103 h_a1 (by ns_tac) (by ns_tac) as ⟨v104, s88, hinv88, h_v104⟩ growing hG carrying h_v25 h_v72 h_v89 dropping h_a1 h_v103 hinv87 s87 v103
  store_step with Store.apply_rep s88 v89 v104 _ _ hinv88 h64 h_v89 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s89, hinv89, h_v105⟩ growing hG carrying h_v25 h_v72 dropping h_v104 h_v89 hinv88 s88 v104 v89
  store_step with Store.apply_rep s89 v72 v105 _ _ hinv89 h64 h_v72 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s90, hinv90, h_v106⟩ growing hG carrying h_v25 dropping h_v105 h_v72 hinv89 s89 v105 v72
  store_step with Store.apply_rep s90 v25 v106 _ _ hinv90 h64 h_v25 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s91, hinv91, h_v107⟩ growing hG carrying dropping h_v106 h_v25 hinv90 s90 v106 v25
  case_done hinv91 hG with h_v107 in EoCases.__eo_prog_bv_srem_eliminate.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_bv-srem-eliminate`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_srem_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_srem_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_srem_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dsrem_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_srem_eliminate x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_srem_eliminate.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_srem_eliminate
  unfold EoCases.__eo_prog_bv_srem_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_srem_eliminate x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dsrem_2deliminate.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dsrem_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_srem_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dsrem_2deliminate.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dsrem_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dsrem_2deliminate s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_srem_eliminate x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dsrem_2deliminate_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 3150000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ssubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ssubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v11 h_v20 hinv4 s4 v11 v20
  store_step with CtorSpec.eo_bvssubo.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v22 hinv6 s6 v22
  store_step with Store.apply_rep s7 v23 a1 _ _ hinv7 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v21 v24 _ _ hinv8 h64 h_v21 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v24 hinv8 s8 v21 v24
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping hinv9 s9
  store_step with CtorSpec.eo_and.constant s10 hinv10 h64 as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping hinv10 s10
  store_step with CtorSpec.eo_and.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 dropping hinv11 s11
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 dropping hinv12 s12
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo_extract.construct s13 e_v30 (by rw [he_v30]; rfl) h_a2 h_a2 hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v29 dropping he_v30 hinv13 e_v30 s13
  store_step with Store.apply_rep s14 v30 a0 _ _ hinv14 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v29 dropping h_v30 hinv14 s14 v30
  store_step with Store.apply_rep s15 v29 v31 _ _ hinv15 h64 h_v29 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 dropping h_v29 h_v31 hinv15 s15 v29 v31
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s16 1#u32 (1) (by rfl) hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v32 dropping hinv16 s16
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s17 e_v34 (by rw [he_v34]; rfl) h_v33 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v32 dropping h_v33 he_v34 hinv17 e_v34 s17 v33
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s18 1#u32 (1) (by rfl) hinv18 h64 as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v32 h_v34 dropping hinv18 s18
  store_step with Store.apply_rep s19 v34 v35 _ _ hinv19 h64 h_v34 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 h_v32 dropping h_v34 h_v35 hinv19 s19 v34 v35
  store_step with Store.apply_rep s20 v32 v36 _ _ hinv20 h64 h_v32 h_v36 (by ns_tac) (by ns_tac) as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v28 dropping h_v32 h_v36 hinv20 s20 v32 v36
  store_step with Store.apply_rep s21 v28 v37 _ _ hinv21 h64 h_v28 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 dropping h_v28 h_v37 hinv21 s21 v28 v37
  store_step with CtorSpec.eo_and.constant s22 hinv22 h64 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 dropping hinv22 s22
  store_step with CtorSpec.eo__3d.constant s23 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 dropping hinv23 s23
  step as ⟨e_v41, he_v41⟩
  store_step with CtorSpec.eo_extract.construct s24 e_v41 (by rw [he_v41]; rfl) h_a2 h_a2 hinv24 h64 as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v40 dropping he_v41 hinv24 e_v41 s24
  store_step with Store.apply_rep s25 v41 a1 _ _ hinv25 h64 h_v41 h_a1 (by ns_tac) (by ns_tac) as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v40 dropping h_v41 hinv25 s25 v41
  store_step with Store.apply_rep s26 v40 v42 _ _ hinv26 h64 h_v40 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 dropping h_v40 h_v42 hinv26 s26 v40 v42
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s27 1#u32 (1) (by rfl) hinv27 h64 as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v43 dropping hinv27 s27
  step as ⟨e_v45, he_v45⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s28 e_v45 (by rw [he_v45]; rfl) h_v44 hinv28 h64 as ⟨v45, s29, hinv29, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v43 dropping h_v44 he_v45 hinv28 e_v45 s28 v44
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by rfl) hinv29 h64 as ⟨v46, s30, hinv30, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v43 h_v45 dropping hinv29 s29
  store_step with Store.apply_rep s30 v45 v46 _ _ hinv30 h64 h_v45 h_v46 (by ns_tac) (by ns_tac) as ⟨v47, s31, hinv31, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 h_v43 dropping h_v45 h_v46 hinv30 s30 v45 v46
  store_step with Store.apply_rep s31 v43 v47 _ _ hinv31 h64 h_v43 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s32, hinv32, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v39 dropping h_v43 h_v47 hinv31 s31 v43 v47
  store_step with Store.apply_rep s32 v39 v48 _ _ hinv32 h64 h_v39 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s33, hinv33, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 dropping h_v39 h_v48 hinv32 s32 v39 v48
  store_step with Store.literal_boolean_spec s33 true hinv33 h64 as ⟨v50, s34, hinv34, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 h_v49 dropping hinv33 s33
  store_step with Store.apply_rep s34 v49 v50 _ _ hinv34 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s35, hinv35, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 h_v38 dropping h_v49 h_v50 hinv34 s34 v49 v50
  store_step with Store.apply_rep s35 v38 v51 _ _ hinv35 h64 h_v38 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s36, hinv36, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v27 dropping h_v38 h_v51 hinv35 s35 v38 v51
  store_step with Store.apply_rep s36 v27 v52 _ _ hinv36 h64 h_v27 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s37, hinv37, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping h_v27 h_v52 hinv36 s36 v27 v52
  store_step with CtorSpec.eo_and.constant s37 hinv37 h64 as ⟨v54, s38, hinv38, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 dropping hinv37 s37
  store_step with CtorSpec.eo__3d.constant s38 hinv38 h64 as ⟨v55, s39, hinv39, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 dropping hinv38 s38
  step as ⟨e_v56, he_v56⟩
  store_step with CtorSpec.eo_extract.construct s39 e_v56 (by rw [he_v56]; rfl) h_a2 h_a2 hinv39 h64 as ⟨v56, s40, hinv40, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v55 dropping he_v56 hinv39 e_v56 s39
  store_step with CtorSpec.eo_bvsub.constant s40 hinv40 h64 as ⟨v57, s41, hinv41, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v55 h_v56 dropping hinv40 s40
  store_step with Store.apply_rep s41 v57 a0 _ _ hinv41 h64 h_v57 h_a0 (by ns_tac) (by ns_tac) as ⟨v58, s42, hinv42, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v55 h_v56 dropping h_v57 hinv41 s41 v57
  store_step with Store.apply_rep s42 v58 a1 _ _ hinv42 h64 h_v58 h_a1 (by ns_tac) (by ns_tac) as ⟨v59, s43, hinv43, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v55 h_v56 dropping h_v58 hinv42 s42 v58
  store_step with Store.apply_rep s43 v56 v59 _ _ hinv43 h64 h_v56 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s44, hinv44, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v55 dropping h_v56 h_v59 hinv43 s43 v56 v59
  store_step with Store.apply_rep s44 v55 v60 _ _ hinv44 h64 h_v55 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s45, hinv45, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 dropping h_v55 h_v60 hinv44 s44 v55 v60
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s45 1#u32 (1) (by rfl) hinv45 h64 as ⟨v62, s46, hinv46, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v61 dropping hinv45 s45
  step as ⟨e_v63, he_v63⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s46 e_v63 (by rw [he_v63]; rfl) h_v62 hinv46 h64 as ⟨v63, s47, hinv47, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v61 dropping h_v62 he_v63 hinv46 e_v63 s46 v62
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by rfl) hinv47 h64 as ⟨v64, s48, hinv48, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v61 h_v63 dropping hinv47 s47
  store_step with Store.apply_rep s48 v63 v64 _ _ hinv48 h64 h_v63 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s49, hinv49, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 h_v61 dropping h_v63 h_v64 hinv48 s48 v63 v64
  store_step with Store.apply_rep s49 v61 v65 _ _ hinv49 h64 h_v61 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s50, hinv50, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v54 dropping h_v61 h_v65 hinv49 s49 v61 v65
  store_step with Store.apply_rep s50 v54 v66 _ _ hinv50 h64 h_v54 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s51, hinv51, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 dropping h_v54 h_v66 hinv50 s50 v54 v66
  store_step with Store.literal_boolean_spec s51 true hinv51 h64 as ⟨v68, s52, hinv52, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 h_v67 dropping hinv51 s51
  store_step with Store.apply_rep s52 v67 v68 _ _ hinv52 h64 h_v67 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s53, hinv53, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 h_v53 dropping h_v67 h_v68 hinv52 s52 v67 v68
  store_step with Store.apply_rep s53 v53 v69 _ _ hinv53 h64 h_v53 h_v69 (by ns_tac) (by ns_tac) as ⟨v70, s54, hinv54, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v26 dropping h_v53 h_v69 hinv53 s53 v53 v69
  store_step with Store.apply_rep s54 v26 v70 _ _ hinv54 h64 h_v26 h_v70 (by ns_tac) (by ns_tac) as ⟨v71, s55, hinv55, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 dropping h_v26 h_v70 hinv54 s54 v26 v70
  store_step with CtorSpec.eo_or.constant s55 hinv55 h64 as ⟨v72, s56, hinv56, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 dropping hinv55 s55
  store_step with CtorSpec.eo_and.constant s56 hinv56 h64 as ⟨v73, s57, hinv57, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 dropping hinv56 s56
  store_step with CtorSpec.eo_and.constant s57 hinv57 h64 as ⟨v74, s58, hinv58, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 dropping hinv57 s57
  store_step with CtorSpec.eo__3d.constant s58 hinv58 h64 as ⟨v75, s59, hinv59, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 dropping hinv58 s58
  step as ⟨e_v76, he_v76⟩
  store_step with CtorSpec.eo_extract.construct s59 e_v76 (by rw [he_v76]; rfl) h_a2 h_a2 hinv59 h64 as ⟨v76, s60, hinv60, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v75 dropping he_v76 hinv59 e_v76 s59
  store_step with Store.apply_rep s60 v76 a0 _ _ hinv60 h64 h_v76 h_a0 (by ns_tac) (by ns_tac) as ⟨v77, s61, hinv61, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v75 dropping h_v76 hinv60 s60 v76
  store_step with Store.apply_rep s61 v75 v77 _ _ hinv61 h64 h_v75 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s62, hinv62, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 dropping h_v75 h_v77 hinv61 s61 v75 v77
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s62 1#u32 (1) (by rfl) hinv62 h64 as ⟨v79, s63, hinv63, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v78 dropping hinv62 s62
  step as ⟨e_v80, he_v80⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s63 e_v80 (by rw [he_v80]; rfl) h_v79 hinv63 h64 as ⟨v80, s64, hinv64, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v78 dropping h_v79 he_v80 hinv63 e_v80 s63 v79
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 0#u32 (0) (by rfl) hinv64 h64 as ⟨v81, s65, hinv65, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v78 h_v80 dropping hinv64 s64
  store_step with Store.apply_rep s65 v80 v81 _ _ hinv65 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s66, hinv66, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 h_v78 dropping h_v80 h_v81 hinv65 s65 v80 v81
  store_step with Store.apply_rep s66 v78 v82 _ _ hinv66 h64 h_v78 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s67, hinv67, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v74 dropping h_v78 h_v82 hinv66 s66 v78 v82
  store_step with Store.apply_rep s67 v74 v83 _ _ hinv67 h64 h_v74 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s68, hinv68, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 dropping h_v74 h_v83 hinv67 s67 v74 v83
  store_step with CtorSpec.eo_and.constant s68 hinv68 h64 as ⟨v85, s69, hinv69, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 dropping hinv68 s68
  store_step with CtorSpec.eo__3d.constant s69 hinv69 h64 as ⟨v86, s70, hinv70, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 dropping hinv69 s69
  step as ⟨e_v87, he_v87⟩
  store_step with CtorSpec.eo_extract.construct s70 e_v87 (by rw [he_v87]; rfl) h_a2 h_a2 hinv70 h64 as ⟨v87, s71, hinv71, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v86 dropping he_v87 hinv70 e_v87 s70
  store_step with Store.apply_rep s71 v87 a1 _ _ hinv71 h64 h_v87 h_a1 (by ns_tac) (by ns_tac) as ⟨v88, s72, hinv72, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v86 dropping h_v87 hinv71 s71 v87
  store_step with Store.apply_rep s72 v86 v88 _ _ hinv72 h64 h_v86 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s73, hinv73, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 dropping h_v86 h_v88 hinv72 s72 v86 v88
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s73 1#u32 (1) (by rfl) hinv73 h64 as ⟨v90, s74, hinv74, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v89 dropping hinv73 s73
  step as ⟨e_v91, he_v91⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s74 e_v91 (by rw [he_v91]; rfl) h_v90 hinv74 h64 as ⟨v91, s75, hinv75, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v89 dropping h_v90 he_v91 hinv74 e_v91 s74 v90
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s75 1#u32 (1) (by rfl) hinv75 h64 as ⟨v92, s76, hinv76, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v89 h_v91 dropping hinv75 s75
  store_step with Store.apply_rep s76 v91 v92 _ _ hinv76 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s77, hinv77, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 h_v89 dropping h_v91 h_v92 hinv76 s76 v91 v92
  store_step with Store.apply_rep s77 v89 v93 _ _ hinv77 h64 h_v89 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s78, hinv78, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v85 dropping h_v89 h_v93 hinv77 s77 v89 v93
  store_step with Store.apply_rep s78 v85 v94 _ _ hinv78 h64 h_v85 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s79, hinv79, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 dropping h_v85 h_v94 hinv78 s78 v85 v94
  store_step with Store.literal_boolean_spec s79 true hinv79 h64 as ⟨v96, s80, hinv80, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 h_v95 dropping hinv79 s79
  store_step with Store.apply_rep s80 v95 v96 _ _ hinv80 h64 h_v95 h_v96 (by ns_tac) (by ns_tac) as ⟨v97, s81, hinv81, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 h_v84 dropping h_v95 h_v96 hinv80 s80 v95 v96
  store_step with Store.apply_rep s81 v84 v97 _ _ hinv81 h64 h_v84 h_v97 (by ns_tac) (by ns_tac) as ⟨v98, s82, hinv82, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v73 dropping h_v84 h_v97 hinv81 s81 v84 v97
  store_step with Store.apply_rep s82 v73 v98 _ _ hinv82 h64 h_v73 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s83, hinv83, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 dropping h_v73 h_v98 hinv82 s82 v73 v98
  store_step with CtorSpec.eo_and.constant s83 hinv83 h64 as ⟨v100, s84, hinv84, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v99 dropping hinv83 s83
  store_step with CtorSpec.eo__3d.constant s84 hinv84 h64 as ⟨v101, s85, hinv85, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_v25 h_v71 h_v72 h_v99 h_v100 dropping hinv84 s84
  step as ⟨e_v102, he_v102⟩
  store_step with CtorSpec.eo_extract.construct s85 e_v102 (by rw [he_v102]; rfl) h_a2 h_a2 hinv85 h64 as ⟨v102, s86, hinv86, h_v102⟩ growing hG carrying h_a0 h_a1 h_v25 h_v71 h_v72 h_v99 h_v100 h_v101 dropping h_a2 he_v102 hinv85 e_v102 s85
  store_step with CtorSpec.eo_bvsub.constant s86 hinv86 h64 as ⟨v103, s87, hinv87, h_v103⟩ growing hG carrying h_a0 h_a1 h_v25 h_v71 h_v72 h_v99 h_v100 h_v101 h_v102 dropping hinv86 s86
  store_step with Store.apply_rep s87 v103 a0 _ _ hinv87 h64 h_v103 h_a0 (by ns_tac) (by ns_tac) as ⟨v104, s88, hinv88, h_v104⟩ growing hG carrying h_a1 h_v25 h_v71 h_v72 h_v99 h_v100 h_v101 h_v102 dropping h_a0 h_v103 hinv87 s87 v103
  store_step with Store.apply_rep s88 v104 a1 _ _ hinv88 h64 h_v104 h_a1 (by ns_tac) (by ns_tac) as ⟨v105, s89, hinv89, h_v105⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v101 h_v102 dropping h_a1 h_v104 hinv88 s88 v104
  store_step with Store.apply_rep s89 v102 v105 _ _ hinv89 h64 h_v102 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s90, hinv90, h_v106⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v101 dropping h_v102 h_v105 hinv89 s89 v102 v105
  store_step with Store.apply_rep s90 v101 v106 _ _ hinv90 h64 h_v101 h_v106 (by ns_tac) (by ns_tac) as ⟨v107, s91, hinv91, h_v107⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 dropping h_v101 h_v106 hinv90 s90 v101 v106
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s91 1#u32 (1) (by rfl) hinv91 h64 as ⟨v108, s92, hinv92, h_v108⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v107 dropping hinv91 s91
  step as ⟨e_v109, he_v109⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s92 e_v109 (by rw [he_v109]; rfl) h_v108 hinv92 h64 as ⟨v109, s93, hinv93, h_v109⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v107 dropping h_v108 he_v109 hinv92 e_v109 s92 v108
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s93 1#u32 (1) (by rfl) hinv93 h64 as ⟨v110, s94, hinv94, h_v110⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v107 h_v109 dropping hinv93 s93
  store_step with Store.apply_rep s94 v109 v110 _ _ hinv94 h64 h_v109 h_v110 (by ns_tac) (by ns_tac) as ⟨v111, s95, hinv95, h_v111⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 h_v107 dropping h_v109 h_v110 hinv94 s94 v109 v110
  store_step with Store.apply_rep s95 v107 v111 _ _ hinv95 h64 h_v107 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s96, hinv96, h_v112⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v100 dropping h_v107 h_v111 hinv95 s95 v107 v111
  store_step with Store.apply_rep s96 v100 v112 _ _ hinv96 h64 h_v100 h_v112 (by ns_tac) (by ns_tac) as ⟨v113, s97, hinv97, h_v113⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 dropping h_v100 h_v112 hinv96 s96 v100 v112
  store_step with Store.literal_boolean_spec s97 true hinv97 h64 as ⟨v114, s98, hinv98, h_v114⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 h_v113 dropping hinv97 s97
  store_step with Store.apply_rep s98 v113 v114 _ _ hinv98 h64 h_v113 h_v114 (by ns_tac) (by ns_tac) as ⟨v115, s99, hinv99, h_v115⟩ growing hG carrying h_v25 h_v71 h_v72 h_v99 dropping h_v113 h_v114 hinv98 s98 v113 v114
  store_step with Store.apply_rep s99 v99 v115 _ _ hinv99 h64 h_v99 h_v115 (by ns_tac) (by ns_tac) as ⟨v116, s100, hinv100, h_v116⟩ growing hG carrying h_v25 h_v71 h_v72 dropping h_v115 h_v99 hinv99 s99 v115 v99
  store_step with Store.apply_rep s100 v72 v116 _ _ hinv100 h64 h_v72 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s101, hinv101, h_v117⟩ growing hG carrying h_v25 h_v71 dropping h_v116 h_v72 hinv100 s100 v116 v72
  store_step with Store.literal_boolean_spec s101 false hinv101 h64 as ⟨v118, s102, hinv102, h_v118⟩ growing hG carrying h_v25 h_v71 h_v117 dropping hinv101 s101
  store_step with Store.apply_rep s102 v117 v118 _ _ hinv102 h64 h_v117 h_v118 (by ns_tac) (by ns_tac) as ⟨v119, s103, hinv103, h_v119⟩ growing hG carrying h_v25 h_v71 dropping h_v117 h_v118 hinv102 s102 v117 v118
  store_step with Store.apply_rep s103 v71 v119 _ _ hinv103 h64 h_v71 h_v119 (by ns_tac) (by ns_tac) as ⟨v120, s104, hinv104, h_v120⟩ growing hG carrying h_v25 dropping h_v119 h_v71 hinv103 s103 v119 v71
  store_step with Store.apply_rep s104 v25 v120 _ _ hinv104 h64 h_v25 h_v120 (by ns_tac) (by ns_tac) as ⟨v121, s105, hinv105, h_v121⟩ growing hG carrying dropping h_v120 h_v25 hinv104 s104 v120 v25
  case_done hinv105 hG with h_v121 in EoCases.__eo_prog_bv_ssubo_eliminate.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_bv-ssubo-eliminate`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ssubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ssubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_ssubo_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dssubo_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ssubo_eliminate x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ssubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ssubo_eliminate
  unfold EoCases.__eo_prog_bv_ssubo_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ssubo_eliminate x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dssubo_2deliminate.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dssubo_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_ssubo_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dssubo_2deliminate.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dssubo_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dssubo_2deliminate s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ssubo_eliminate x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dssubo_2deliminate_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dsub_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dsub_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_sub_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_sub_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dsub_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvsub.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_bvadd.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo_bvadd.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping hinv7 s7
  store_step with CtorSpec.eo_bvneg.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v4 h_v6 h_v7 dropping h_a1 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v7 v9 _ _ hinv10 h64 h_v7 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v4 h_v6 dropping h_v7 h_v9 hinv10 s10 v7 v9
  store_step with CtorSpec.eo_bvadd.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_v4 h_v6 h_v10 dropping hinv11 s11
  store_step with ih.eo__24eo_5ftypeof s12 a0 _ hinv12 h64 (hG.rem hrem) h_a0 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v6 h_v10 h_v11 dropping h_a0 hinv12 s12
  store_step with ih.eo__24eo_5fnil s13 v11 v12 _ _ hinv13 h64 (hG.rem hrem) h_v11 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v6 h_v10 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_mk_rep s14 v10 v13 _ _ hinv14 h64 h_v10 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v6 dropping h_v10 h_v13 hinv14 s14 v10 v13
  store_step with Store.apply_mk_rep s15 v6 v14 _ _ hinv15 h64 h_v6 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 dropping h_v14 h_v6 hinv15 s15 v14 v6
  store_step with Store.apply_mk_rep s16 v4 v15 _ _ hinv16 h64 h_v4 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v4 hinv16 s16 v15 v4
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bv_sub_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_sub_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dsub_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_sub_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_sub_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_sub_eliminate
  unfold EoCases.__eo_prog_bv_sub_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dsub_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dsub_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_sub_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dsub_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dsub_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dsub_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_sub_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dsub_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dsub_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dsub_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dsub_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_sub_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dsub_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_uaddo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_uaddo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvuaddo.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping hinv3 s3
  store_step with Store.apply_rep s4 v14 a0 _ _ hinv4 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v14 hinv4 s4 v14
  store_step with Store.apply_rep s5 v15 a1 _ _ hinv5 h64 h_v15 h_a1 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v13 v16 _ _ hinv6 h64 h_v13 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v13 h_v16 hinv6 s6 v13 v16
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv7 s7
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo_extract.construct s8 e_v19 (by rw [he_v19]; rfl) h_a2 h_a2 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 dropping h_a2 he_v19 hinv8 e_v19 s8
  store_step with CtorSpec.eo_bvadd.constant s9 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 dropping hinv9 s9
  store_step with CtorSpec.eo_concat.constant s10 hinv10 h64 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 dropping hinv10 s10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by rfl) hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v21 dropping hinv11 s11
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s12 e_v23 (by rw [he_v23]; rfl) h_v22 hinv12 h64 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v21 dropping h_v22 he_v23 hinv12 e_v23 s12 v22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v21 h_v23 dropping hinv13 s13
  store_step with Store.apply_rep s14 v23 v24 _ _ hinv14 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v21 dropping h_v23 h_v24 hinv14 s14 v23 v24
  store_step with Store.apply_rep s15 v21 v25 _ _ hinv15 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 dropping h_v21 h_v25 hinv15 s15 v21 v25
  store_step with CtorSpec.eo_concat.constant s16 hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v26 dropping hinv16 s16
  store_step with Store.apply_rep s17 v27 a0 _ _ hinv17 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v26 dropping h_v27 hinv17 s17 v27
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s18 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv18 h64 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v26 h_v28 dropping hinv18 s18
  store_step with Store.apply_rep s19 v28 v29 _ _ hinv19 h64 h_v28 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 h_v26 dropping h_v28 h_v29 hinv19 s19 v28 v29
  store_step with Store.apply_rep s20 v26 v30 _ _ hinv20 h64 h_v26 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s21, hinv21, h_v31⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 dropping h_v26 h_v30 hinv20 s20 v26 v30
  store_step with Store.apply_rep s21 v20 v31 _ _ hinv21 h64 h_v20 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s22, hinv22, h_v32⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 dropping h_v20 h_v31 hinv21 s21 v20 v31
  store_step with CtorSpec.eo_bvadd.constant s22 hinv22 h64 as ⟨v33, s23, hinv23, h_v33⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 dropping hinv22 s22
  store_step with CtorSpec.eo_concat.constant s23 hinv23 h64 as ⟨v34, s24, hinv24, h_v34⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 dropping hinv23 s23
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s24 1#u32 (1) (by rfl) hinv24 h64 as ⟨v35, s25, hinv25, h_v35⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 h_v34 dropping hinv24 s24
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s25 e_v36 (by rw [he_v36]; rfl) h_v35 hinv25 h64 as ⟨v36, s26, hinv26, h_v36⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 h_v34 dropping h_v35 he_v36 hinv25 e_v36 s25 v35
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by rfl) hinv26 h64 as ⟨v37, s27, hinv27, h_v37⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 h_v34 h_v36 dropping hinv26 s26
  store_step with Store.apply_rep s27 v36 v37 _ _ hinv27 h64 h_v36 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s28, hinv28, h_v38⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 h_v34 dropping h_v36 h_v37 hinv27 s27 v36 v37
  store_step with Store.apply_rep s28 v34 v38 _ _ hinv28 h64 h_v34 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s29, hinv29, h_v39⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 dropping h_v34 h_v38 hinv28 s28 v34 v38
  store_step with CtorSpec.eo_concat.constant s29 hinv29 h64 as ⟨v40, s30, hinv30, h_v40⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v32 h_v33 h_v39 dropping hinv29 s29
  store_step with Store.apply_rep s30 v40 a1 _ _ hinv30 h64 h_v40 h_a1 (by ns_tac) (by ns_tac) as ⟨v41, s31, hinv31, h_v41⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v33 h_v39 dropping h_a1 h_v40 hinv30 s30 v40
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s31 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv31 h64 as ⟨v42, s32, hinv32, h_v42⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v33 h_v39 h_v41 dropping hinv31 s31
  store_step with Store.apply_rep s32 v41 v42 _ _ hinv32 h64 h_v41 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s33, hinv33, h_v43⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v33 h_v39 dropping h_v41 h_v42 hinv32 s32 v41 v42
  store_step with Store.apply_rep s33 v39 v43 _ _ hinv33 h64 h_v39 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s34, hinv34, h_v44⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v33 dropping h_v39 h_v43 hinv33 s33 v39 v43
  store_step with Store.apply_rep s34 v33 v44 _ _ hinv34 h64 h_v33 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s35, hinv35, h_v45⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 dropping h_v33 h_v44 hinv34 s34 v33 v44
  store_step with CtorSpec.eo_bvadd.constant s35 hinv35 h64 as ⟨v46, s36, hinv36, h_v46⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 dropping hinv35 s35
  store_step with CtorSpec.eo_concat.constant s36 hinv36 h64 as ⟨v47, s37, hinv37, h_v47⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 dropping hinv36 s36
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s37 1#u32 (1) (by rfl) hinv37 h64 as ⟨v48, s38, hinv38, h_v48⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v47 dropping hinv37 s37
  step as ⟨e_v49, he_v49⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s38 e_v49 (by rw [he_v49]; rfl) h_v48 hinv38 h64 as ⟨v49, s39, hinv39, h_v49⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v47 dropping h_v48 he_v49 hinv38 e_v49 s38 v48
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s39 0#u32 (0) (by rfl) hinv39 h64 as ⟨v50, s40, hinv40, h_v50⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v47 h_v49 dropping hinv39 s39
  store_step with Store.apply_rep s40 v49 v50 _ _ hinv40 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s41, hinv41, h_v51⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v47 dropping h_v49 h_v50 hinv40 s40 v49 v50
  store_step with Store.apply_rep s41 v47 v51 _ _ hinv41 h64 h_v47 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s42, hinv42, h_v52⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 dropping h_v47 h_v51 hinv41 s41 v47 v51
  store_step with CtorSpec.eo_concat.constant s42 hinv42 h64 as ⟨v53, s43, hinv43, h_v53⟩ growing hG carrying h_a0 h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v52 dropping hinv42 s42
  store_step with Store.apply_rep s43 v53 a0 _ _ hinv43 h64 h_v53 h_a0 (by ns_tac) (by ns_tac) as ⟨v54, s44, hinv44, h_v54⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v52 dropping h_a0 h_v53 hinv43 s43 v53
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s44 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv44 h64 as ⟨v55, s45, hinv45, h_v55⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v52 h_v54 dropping hinv44 s44
  store_step with Store.apply_rep s45 v54 v55 _ _ hinv45 h64 h_v54 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s46, hinv46, h_v56⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 h_v52 dropping h_v54 h_v55 hinv45 s45 v54 v55
  store_step with Store.apply_rep s46 v52 v56 _ _ hinv46 h64 h_v52 h_v56 (by ns_tac) (by ns_tac) as ⟨v57, s47, hinv47, h_v57⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 dropping h_v52 h_v56 hinv46 s46 v52 v56
  store_step with ih.eo__24eo_5ftypeof s47 v57 _ hinv47 h64 (hG.rem hrem) h_v57 as ⟨v58, s48, hinv48, h_v58⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 h_v46 dropping h_v57 hinv47 s47 v57
  store_step with ih.eo__24eo_5fnil s48 v46 v58 _ _ hinv48 h64 (hG.rem hrem) h_v46 h_v58 as ⟨v59, s49, hinv49, h_v59⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 h_v45 dropping h_v46 h_v58 hinv48 s48 v46 v58
  store_step with Store.apply_mk_rep s49 v45 v59 _ _ hinv49 h64 h_v45 h_v59 as ⟨v60, s50, hinv50, h_v60⟩ growing hG carrying h_v17 h_v18 h_v19 h_v32 dropping h_v45 h_v59 hinv49 s49 v45 v59
  store_step with Store.apply_mk_rep s50 v32 v60 _ _ hinv50 h64 h_v32 h_v60 as ⟨v61, s51, hinv51, h_v61⟩ growing hG carrying h_v17 h_v18 h_v19 dropping h_v32 h_v60 hinv50 s50 v32 v60
  store_step with Store.apply_mk_rep s51 v19 v61 _ _ hinv51 h64 h_v19 h_v61 as ⟨v62, s52, hinv52, h_v62⟩ growing hG carrying h_v17 h_v18 dropping h_v19 h_v61 hinv51 s51 v19 v61
  store_step with Store.apply_mk_rep s52 v18 v62 _ _ hinv52 h64 h_v18 h_v62 as ⟨v63, s53, hinv53, h_v63⟩ growing hG carrying h_v17 dropping h_v18 h_v62 hinv52 s52 v18 v62
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s53 1#u32 (1) (by rfl) hinv53 h64 as ⟨v64, s54, hinv54, h_v64⟩ growing hG carrying h_v17 h_v63 dropping hinv53 s53
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s54 e_v65 (by rw [he_v65]; rfl) h_v64 hinv54 h64 as ⟨v65, s55, hinv55, h_v65⟩ growing hG carrying h_v17 h_v63 dropping h_v64 he_v65 hinv54 e_v65 s54 v64
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s55 1#u32 (1) (by rfl) hinv55 h64 as ⟨v66, s56, hinv56, h_v66⟩ growing hG carrying h_v17 h_v63 h_v65 dropping hinv55 s55
  store_step with Store.apply_rep s56 v65 v66 _ _ hinv56 h64 h_v65 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s57, hinv57, h_v67⟩ growing hG carrying h_v17 h_v63 dropping h_v65 h_v66 hinv56 s56 v65 v66
  store_step with Store.apply_mk_rep s57 v63 v67 _ _ hinv57 h64 h_v63 h_v67 as ⟨v68, s58, hinv58, h_v68⟩ growing hG carrying h_v17 dropping h_v63 h_v67 hinv57 s57 v63 v67
  store_step with Store.apply_mk_rep s58 v17 v68 _ _ hinv58 h64 h_v17 h_v68 as ⟨v69, s59, hinv59, h_v69⟩ growing hG carrying dropping h_v17 h_v68 hinv58 s58 v17 v68
  case_done hinv59 hG with h_v69 in EoCases.__eo_prog_bv_uaddo_eliminate.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_bv-uaddo-eliminate`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_uaddo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_uaddo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_uaddo_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2duaddo_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_uaddo_eliminate x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_uaddo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_uaddo_eliminate
  unfold EoCases.__eo_prog_bv_uaddo_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_uaddo_eliminate x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2duaddo_2deliminate.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2duaddo_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_uaddo_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2duaddo_2deliminate.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2duaddo_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2duaddo_2deliminate s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_uaddo_eliminate x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2duaddo_2deliminate_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dudiv_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dudiv_2done s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_udiv_one.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_udiv_one.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dudiv_2done
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvudiv.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_a1 he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_a0 h_v7 hinv8 s8 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_udiv_one.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_udiv_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dudiv_2done.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_udiv_one x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_udiv_one.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_udiv_one
  unfold EoCases.__eo_prog_bv_udiv_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dudiv_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dudiv_2done s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_udiv_one x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dudiv_2done.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dudiv_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dudiv_2done_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_udiv_one.case_0

theorem eo__24eo_5fprog_5fbv_2dudiv_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dudiv_2done.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dudiv_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dudiv_2done s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_udiv_one x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dudiv_2done_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo_int_2eispow2.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v20 h_v21 dropping h_a6 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3e.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v28 a1 with h_v28 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v25 dropping h_v27 h_v28 h_v29 hinv5 s5 v27 v28 v29
  pat_same v25 v30 with h_v25 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 dropping h_v25 h_v30 hinv6 s6 v25 v30
  pat_same v18 v31 with h_v18 h_v31 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v33, x_v33, h_v33⟩ else hinv7 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v33 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v40, s8, hinv8, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v36 h_v38 h_v39 dropping h_a7 h_v18 h_v31 h_v33 h_v35 hinv7 s7 v18 v31 v33 v35
  pat_same v38 v40 with h_v38 h_v40 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v39 a3 with h_v39 h_a3 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v36 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v42 h_v43 dropping h_v36 h_v38 h_v39 h_v40 hinv8 s8 v36 v38 v39 v40
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v43 a1 with h_v43 h_a1 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v46, x_v46, h_v46⟩ else hinv9 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v46 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v48 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v53, s10, hinv10, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v49 h_v51 h_v52 dropping h_a8 h_v42 h_v43 h_v44 h_v46 h_v48 hinv9 s9 v42 v43 v44 v46 v48
  pat_same v51 v53 with h_v51 h_v53 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v52 a4 with h_v52 h_a4 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v49 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_unapply h_v55 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v60, s11, hinv11, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v56 h_v58 h_v59 dropping h_v49 h_v51 h_v52 h_v53 h_v55 hinv10 s10 v49 v51 v52 v53 v55
  pat_same v58 v60 with h_v58 h_v60 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  pat_same v59 a2 with h_v59 h_a2 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by rfl) hinv11 h64 as ⟨v61, s12, hinv12, h_v61⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v56 dropping h_v58 h_v59 h_v60 hinv11 s11 v58 v59 v60
  pat_same v56 v61 with h_v56 h_v61 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v62, s13, hinv13, h_v62⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v56 h_v61 hinv12 s12 v56 v61
  store_step with CtorSpec.eo_bvudiv.constant s13 hinv13 h64 as ⟨v63, s14, hinv14, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v62 dropping hinv13 s13
  store_step with Store.apply_rep s14 v63 a0 _ _ hinv14 h64 h_v63 h_a0 (by ns_tac) (by ns_tac) as ⟨v64, s15, hinv15, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v62 dropping h_v63 hinv14 s14 v63
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s15 e_v65 (by rw [he_v65]; rfl) h_a2 hinv15 h64 as ⟨v65, s16, hinv16, h_v65⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v62 h_v64 dropping h_a2 he_v65 hinv15 e_v65 s15
  store_step with Store.apply_rep s16 v65 a1 _ _ hinv16 h64 h_v65 h_a1 (by ns_tac) (by ns_tac) as ⟨v66, s17, hinv17, h_v66⟩ growing hG carrying h_a0 h_a3 h_a4 h_v62 h_v64 dropping h_a1 h_v65 hinv16 s16 v65
  store_step with Store.apply_rep s17 v64 v66 _ _ hinv17 h64 h_v64 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s18, hinv18, h_v67⟩ growing hG carrying h_a0 h_a3 h_a4 h_v62 dropping h_v64 h_v66 hinv17 s17 v64 v66
  store_step with Store.apply_rep s18 v62 v67 _ _ hinv18 h64 h_v62 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s19, hinv19, h_v68⟩ growing hG carrying h_a0 h_a3 h_a4 dropping h_v62 h_v67 hinv18 s18 v62 v67
  store_step with CtorSpec.eo_concat.constant s19 hinv19 h64 as ⟨v69, s20, hinv20, h_v69⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 dropping hinv19 s19
  step as ⟨e_v70, he_v70⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s20 e_v70 (by rw [he_v70]; rfl) h_a3 hinv20 h64 as ⟨v70, s21, hinv21, h_v70⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 h_v69 dropping he_v70 hinv20 e_v70 s20
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s21 0#u32 (0) (by rfl) hinv21 h64 as ⟨v71, s22, hinv22, h_v71⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 h_v69 h_v70 dropping hinv21 s21
  store_step with Store.apply_rep s22 v70 v71 _ _ hinv22 h64 h_v70 h_v71 (by ns_tac) (by ns_tac) as ⟨v72, s23, hinv23, h_v72⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 h_v69 dropping h_v70 h_v71 hinv22 s22 v70 v71
  store_step with Store.apply_rep s23 v69 v72 _ _ hinv23 h64 h_v69 h_v72 (by ns_tac) (by ns_tac) as ⟨v73, s24, hinv24, h_v73⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 dropping h_v69 h_v72 hinv23 s23 v69 v72
  store_step with CtorSpec.eo_concat.constant s24 hinv24 h64 as ⟨v74, s25, hinv25, h_v74⟩ growing hG carrying h_a0 h_a3 h_a4 h_v68 h_v73 dropping hinv24 s24
  step as ⟨e_v75, he_v75⟩
  store_step with CtorSpec.eo_extract.construct s25 e_v75 (by rw [he_v75]; rfl) h_a4 h_a3 hinv25 h64 as ⟨v75, s26, hinv26, h_v75⟩ growing hG carrying h_a0 h_v68 h_v73 h_v74 dropping h_a3 h_a4 he_v75 hinv25 e_v75 s25
  store_step with Store.apply_rep s26 v75 a0 _ _ hinv26 h64 h_v75 h_a0 (by ns_tac) (by ns_tac) as ⟨v76, s27, hinv27, h_v76⟩ growing hG carrying h_v68 h_v73 h_v74 dropping h_a0 h_v75 hinv26 s26 v75
  store_step with Store.apply_rep s27 v74 v76 _ _ hinv27 h64 h_v74 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s28, hinv28, h_v77⟩ growing hG carrying h_v68 h_v73 dropping h_v74 h_v76 hinv27 s27 v74 v76
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v78, s29, hinv29, h_v78⟩ growing hG carrying h_v68 h_v73 h_v77 dropping hinv28 s28
  store_step with Store.apply_rep s29 v77 v78 _ _ hinv29 h64 h_v77 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s30, hinv30, h_v79⟩ growing hG carrying h_v68 h_v73 dropping h_v77 h_v78 hinv29 s29 v77 v78
  store_step with Store.apply_rep s30 v73 v79 _ _ hinv30 h64 h_v73 h_v79 (by ns_tac) (by ns_tac) as ⟨v80, s31, hinv31, h_v80⟩ growing hG carrying h_v68 dropping h_v73 h_v79 hinv30 s30 v73 v79
  store_step with Store.apply_rep s31 v68 v80 _ _ hinv31 h64 h_v68 h_v80 (by ns_tac) (by ns_tac) as ⟨v81, s32, hinv32, h_v81⟩ growing hG carrying dropping h_v68 h_v80 hinv31 s31 v68 v80
  case_done hinv32 hG with h_v81 in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v35 hn_v36 hn_v38 hn_v39 hn_v42 hn_v43 hn_v48 hn_v49 hn_v51 hn_v52 hn_v55 hn_v56 hn_v58 hn_v59

/-- Case 0 of `$eo_prog_bv-udiv-pow2-not-one`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 = case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_udiv_pow2_not_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_bv_udiv_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_udiv_pow2_not_one
  unfold EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_udiv_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_udiv_pow2_not_one.case_0

theorem eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_bv_udiv_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dudiv_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dudiv_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_udiv_zero.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_udiv_zero.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dudiv_2dzero
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvudiv.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 h_v2 dropping he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with CtorSpec.eo_bvnot.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_v7 dropping hinv8 s8
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s9 e_v9 (by rw [he_v9]; rfl) h_a1 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_a1 he_v9 hinv9 e_v9 s9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v7 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v7 h_v8 dropping h_v10 h_v9 hinv11 s11 v10 v9
  store_step with Store.apply_rep s12 v8 v11 _ _ hinv12 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v7 dropping h_v11 h_v8 hinv12 s12 v11 v8
  store_step with Store.apply_rep s13 v7 v12 _ _ hinv13 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying dropping h_v12 h_v7 hinv13 s13 v12 v7
  case_done hinv14 hG with h_v13 in EoCases.__eo_prog_bv_udiv_zero.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_udiv_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dudiv_2dzero.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_udiv_zero x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_udiv_zero.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_udiv_zero
  unfold EoCases.__eo_prog_bv_udiv_zero.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dudiv_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dudiv_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_udiv_zero x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dudiv_2dzero.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dudiv_2dzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dudiv_2dzero_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_udiv_zero.case_0

theorem eo__24eo_5fprog_5fbv_2dudiv_2dzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dudiv_2dzero.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dudiv_2dzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dudiv_2dzero s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_udiv_zero x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dudiv_2dzero_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2duge_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2duge_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_uge_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_uge_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2duge_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvuge.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_bvule.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_uge_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_uge_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2duge_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_uge_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_uge_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_uge_eliminate
  unfold EoCases.__eo_prog_bv_uge_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2duge_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2duge_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_uge_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2duge_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2duge_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2duge_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_uge_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2duge_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2duge_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2duge_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2duge_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_uge_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2duge_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dugt_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dugt_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ugt_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ugt_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dugt_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvugt.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_bvult.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v4 dropping h_a1 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_a0 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__eo_prog_bv_ugt_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ugt_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dugt_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ugt_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ugt_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ugt_eliminate
  unfold EoCases.__eo_prog_bv_ugt_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dugt_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dugt_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ugt_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dugt_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dugt_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dugt_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ugt_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dugt_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dugt_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dugt_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dugt_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ugt_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dugt_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dugt_2durem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dugt_2durem s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ugt_urem.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ugt_urem.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dugt_2durem
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ugt_urem.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvugt.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping hinv3 s3
  store_step with CtorSpec.eo_bvurem.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 dropping hinv4 s4
  store_step with Store.apply_rep s5 v15 a0 _ _ hinv5 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 dropping h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v16 a1 _ _ hinv6 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 dropping h_v16 hinv6 s6 v16
  store_step with Store.apply_rep s7 v14 v17 _ _ hinv7 h64 h_v14 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v14 h_v17 hinv7 s7 v14 v17
  store_step with Store.apply_rep s8 v18 a1 _ _ hinv8 h64 h_v18 h_a1 (by ns_tac) (by ns_tac) as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v18 hinv8 s8 v18
  store_step with Store.apply_rep s9 v13 v19 _ _ hinv9 h64 h_v13 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v13 h_v19 hinv9 s9 v13 v19
  store_step with CtorSpec.eo_and.constant s10 hinv10 h64 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v20 dropping hinv10 s10
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v20 h_v21 dropping hinv11 s11
  store_step with Store.apply_rep s12 v22 a1 _ _ hinv12 h64 h_v22 h_a1 (by ns_tac) (by ns_tac) as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a2 h_v20 h_v21 dropping h_a1 h_v22 hinv12 s12 v22
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s13 e_v24 (by rw [he_v24]; rfl) h_a2 hinv13 h64 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a0 h_a2 h_v20 h_v21 h_v23 dropping he_v24 hinv13 e_v24 s13
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a0 h_a2 h_v20 h_v21 h_v23 h_v24 dropping hinv14 s14
  store_step with Store.apply_rep s15 v24 v25 _ _ hinv15 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a0 h_a2 h_v20 h_v21 h_v23 dropping h_v24 h_v25 hinv15 s15 v24 v25
  store_step with Store.apply_rep s16 v23 v26 _ _ hinv16 h64 h_v23 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_a0 h_a2 h_v20 h_v21 dropping h_v23 h_v26 hinv16 s16 v23 v26
  store_step with Store.apply_rep s17 v21 v27 _ _ hinv17 h64 h_v21 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_a0 h_a2 h_v20 dropping h_v21 h_v27 hinv17 s17 v21 v27
  store_step with CtorSpec.eo_and.constant s18 hinv18 h64 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_a0 h_a2 h_v20 h_v28 dropping hinv18 s18
  store_step with CtorSpec.eo_bvugt.constant s19 hinv19 h64 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_a0 h_a2 h_v20 h_v28 h_v29 dropping hinv19 s19
  store_step with Store.apply_rep s20 v30 a0 _ _ hinv20 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s21, hinv21, h_v31⟩ growing hG carrying h_a2 h_v20 h_v28 h_v29 dropping h_a0 h_v30 hinv20 s20 v30
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s21 e_v32 (by rw [he_v32]; rfl) h_a2 hinv21 h64 as ⟨v32, s22, hinv22, h_v32⟩ growing hG carrying h_v20 h_v28 h_v29 h_v31 dropping h_a2 he_v32 hinv21 e_v32 s21
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s22 0#u32 (0) (by rfl) hinv22 h64 as ⟨v33, s23, hinv23, h_v33⟩ growing hG carrying h_v20 h_v28 h_v29 h_v31 h_v32 dropping hinv22 s22
  store_step with Store.apply_rep s23 v32 v33 _ _ hinv23 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s24, hinv24, h_v34⟩ growing hG carrying h_v20 h_v28 h_v29 h_v31 dropping h_v32 h_v33 hinv23 s23 v32 v33
  store_step with Store.apply_rep s24 v31 v34 _ _ hinv24 h64 h_v31 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s25, hinv25, h_v35⟩ growing hG carrying h_v20 h_v28 h_v29 dropping h_v31 h_v34 hinv24 s24 v31 v34
  store_step with Store.apply_rep s25 v29 v35 _ _ hinv25 h64 h_v29 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s26, hinv26, h_v36⟩ growing hG carrying h_v20 h_v28 dropping h_v29 h_v35 hinv25 s25 v29 v35
  store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v37, s27, hinv27, h_v37⟩ growing hG carrying h_v20 h_v28 h_v36 dropping hinv26 s26
  store_step with Store.apply_rep s27 v36 v37 _ _ hinv27 h64 h_v36 h_v37 (by ns_tac) (by ns_tac) as ⟨v38, s28, hinv28, h_v38⟩ growing hG carrying h_v20 h_v28 dropping h_v36 h_v37 hinv27 s27 v36 v37
  store_step with Store.apply_rep s28 v28 v38 _ _ hinv28 h64 h_v28 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s29, hinv29, h_v39⟩ growing hG carrying h_v20 dropping h_v28 h_v38 hinv28 s28 v28 v38
  store_step with Store.apply_rep s29 v20 v39 _ _ hinv29 h64 h_v20 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s30, hinv30, h_v40⟩ growing hG carrying dropping h_v20 h_v39 hinv29 s29 v20 v39
  case_done hinv30 hG with h_v40 in EoCases.__eo_prog_bv_ugt_urem.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_bv-ugt-urem`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dugt_2durem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dugt_2durem s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ugt_urem.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ugt_urem.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dugt_2durem s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2dugt_2durem s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dugt_2durem case_0_eo__24eo_5fprog_5fbv_2dugt_2durem
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dugt_2durem_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_ugt_urem` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dugt_2durem.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ugt_urem x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ugt_urem.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ugt_urem
  unfold EoCases.__eo_prog_bv_ugt_urem.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dugt_2durem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dugt_2durem s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ugt_urem x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dugt_2durem.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dugt_2durem
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dugt_2durem_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_ugt_urem.case_0

theorem eo__24eo_5fprog_5fbv_2dugt_2durem_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dugt_2durem.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dugt_2durem
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dugt_2durem s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ugt_urem x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dugt_2durem_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dule_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dule_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ule_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ule_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dule_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvule.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_not.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_bvult.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a1 _ _ hinv7 h64 h_v6 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v4 h_v5 dropping h_a1 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v4 dropping h_v5 h_v8 hinv9 s9 v5 v8
  store_step with Store.apply_rep s10 v4 v9 _ _ hinv10 h64 h_v4 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v4 h_v9 hinv10 s10 v4 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_bv_ule_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ule_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dule_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ule_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ule_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ule_eliminate
  unfold EoCases.__eo_prog_bv_ule_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dule_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dule_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ule_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dule_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dule_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dule_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ule_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dule_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dule_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dule_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dule_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ule_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dule_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dule_2dmax_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dule_2dmax s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ule_max.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ule_max.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dule_2dmax
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v14, x_v14, h_v14⟩ else hinv2 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v14 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 h_v19 h_v20 dropping h_a4 h_v10 h_v11 h_v12 h_v14 h_v16 hinv2 s2 v10 v11 v12 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_same v20 a1 with h_v20 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v17 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__2d.constant s3 hinv3 h64 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_v24 h_v26 h_v27 dropping h_v17 h_v19 h_v20 h_v21 h_v23 hinv3 s3 v17 v19 v20 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_v24 h_v30 h_v31 dropping h_v26 h_v27 h_v28 hinv4 s4 v26 v27 v28
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__40bvsize.constant s5 hinv5 h64 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_v24 h_v34 h_v35 dropping h_v30 h_v31 h_v32 hinv5 s5 v30 v31 v32
  pat_same v34 v36 with h_v34 h_v36 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ule_max.case_0
  pat_same v35 a0 with h_v35 h_a0 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_ule_max.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_v24 dropping h_v34 h_v35 h_v36 hinv6 s6 v34 v35 v36
  pat_same v24 v37 with h_v24 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_ule_max.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v38, s8, hinv8, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v24 h_v37 hinv7 s7 v24 v37
  store_step with CtorSpec.eo_bvule.constant s8 hinv8 h64 as ⟨v39, s9, hinv9, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_v38 dropping hinv8 s8
  store_step with Store.apply_rep s9 v39 a0 _ _ hinv9 h64 h_v39 h_a0 (by ns_tac) (by ns_tac) as ⟨v40, s10, hinv10, h_v40⟩ growing hG carrying h_a1 h_a2 h_v38 dropping h_a0 h_v39 hinv9 s9 v39
  step as ⟨e_v41, he_v41⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s10 e_v41 (by rw [he_v41]; rfl) h_a2 hinv10 h64 as ⟨v41, s11, hinv11, h_v41⟩ growing hG carrying h_a1 h_v38 h_v40 dropping h_a2 he_v41 hinv10 e_v41 s10
  store_step with Store.apply_rep s11 v41 a1 _ _ hinv11 h64 h_v41 h_a1 (by ns_tac) (by ns_tac) as ⟨v42, s12, hinv12, h_v42⟩ growing hG carrying h_v38 h_v40 dropping h_a1 h_v41 hinv11 s11 v41
  store_step with Store.apply_rep s12 v40 v42 _ _ hinv12 h64 h_v40 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s13, hinv13, h_v43⟩ growing hG carrying h_v38 dropping h_v40 h_v42 hinv12 s12 v40 v42
  store_step with Store.apply_rep s13 v38 v43 _ _ hinv13 h64 h_v38 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s14, hinv14, h_v44⟩ growing hG carrying dropping h_v38 h_v43 hinv13 s13 v38 v43
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v45, s15, hinv15, h_v45⟩ growing hG carrying h_v44 dropping hinv14 s14
  store_step with Store.apply_rep s15 v44 v45 _ _ hinv15 h64 h_v44 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s16, hinv16, h_v46⟩ growing hG carrying dropping h_v44 h_v45 hinv15 s15 v44 v45
  case_done hinv16 hG with h_v46 in EoCases.__eo_prog_bv_ule_max.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24 hn_v26 hn_v27 hn_v30 hn_v31 hn_v34 hn_v35

/-- Case 0 of `$eo_prog_bv-ule-max`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dule_2dmax_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dule_2dmax s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ule_max.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ule_max.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dule_2dmax s a0 a1 a2 a3 a4 = case_0_eo__24eo_5fprog_5fbv_2dule_2dmax s a0 a1 a2 a3 a4 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dule_2dmax case_0_eo__24eo_5fprog_5fbv_2dule_2dmax
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dule_2dmax_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_ule_max` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dule_2dmax.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_ule_max x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ule_max.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ule_max
  unfold EoCases.__eo_prog_bv_ule_max.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dule_2dmax_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dule_2dmax s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ule_max x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dule_2dmax.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dule_2dmax
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dule_2dmax_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_ule_max.case_0

theorem eo__24eo_5fprog_5fbv_2dule_2dmax_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dule_2dmax.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dule_2dmax
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dule_2dmax s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_ule_max x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dule_2dmax_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dule_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dule_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ule_self.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ule_self.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dule_2dself
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_bvule.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v4 h_v5 hinv6 s6 v4 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bv_ule_self.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ule_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dule_2dself.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ule_self x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ule_self.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ule_self
  unfold EoCases.__eo_prog_bv_ule_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dule_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dule_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ule_self x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dule_2dself.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dule_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dule_2dself_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ule_self.case_0

theorem eo__24eo_5fprog_5fbv_2dule_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dule_2dself.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dule_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dule_2dself s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ule_self x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dule_2dself_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dule_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dule_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ule_zero.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ule_zero.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dule_2dzero
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvule.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s10 e_v10 (by rw [he_v10]; rfl) h_a1 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v7 h_v9 dropping h_a1 he_v10 hinv10 e_v10 s10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 0#u32 (0) (by rfl) hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v7 h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v10 v11 _ _ hinv12 h64 h_v10 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v7 h_v9 dropping h_v10 h_v11 hinv12 s12 v10 v11
  store_step with Store.apply_rep s13 v9 v12 _ _ hinv13 h64 h_v9 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v7 dropping h_v12 h_v9 hinv13 s13 v12 v9
  store_step with Store.apply_rep s14 v7 v13 _ _ hinv14 h64 h_v7 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v13 h_v7 hinv14 s14 v13 v7
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bv_ule_zero.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ule_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dule_2dzero.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ule_zero x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ule_zero.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ule_zero
  unfold EoCases.__eo_prog_bv_ule_zero.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dule_2dzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dule_2dzero s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ule_zero x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dule_2dzero.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dule_2dzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dule_2dzero_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ule_zero.case_0

theorem eo__24eo_5fprog_5fbv_2dule_2dzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dule_2dzero.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dule_2dzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dule_2dzero s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ule_zero x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dule_2dzero_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_add_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_add_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_same v7 a3 with h_v7 h_a3 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v10 as ⟨v13, x_v13, h_v13⟩ else hinv1 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  obtain hn_v13 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv1 h_v10
  pat_same v13 a4 with h_v13 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 1#u32 (1) (by rfl) hinv1 h64 as ⟨v14, s2, hinv2, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 dropping h_v10 h_v13 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v13 v4 v6 v7 v8
  pat_same v11 v14 with h_v11 h_v14 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v16 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v19 h_v21 h_v22 dropping h_a6 h_v11 h_v14 h_v16 h_v18 hinv2 s2 v11 v14 v16 v18
  pat_same v21 v23 with h_v21 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_same v22 a4 with h_v22 h_a4 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_unapply h_v19 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  store_step with CtorSpec.eo__40bvsize.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v25 h_v26 dropping h_v19 h_v21 h_v22 h_v23 hinv3 s3 v19 v21 v22 v23
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  pat_same v26 a0 with h_v26 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ult_add_one.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v25 h_v26 h_v27 hinv4 s4 v25 v26 v27
  store_step with CtorSpec.eo_bvult.constant s5 hinv5 h64 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v28 dropping hinv5 s5
  store_step with Store.apply_rep s6 v29 a0 _ _ hinv6 h64 h_v29 h_a0 (by ns_tac) (by ns_tac) as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v28 dropping h_v29 hinv6 s6 v29
  store_step with CtorSpec.eo_bvadd.constant s7 hinv7 h64 as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v28 h_v30 dropping hinv7 s7
  store_step with CtorSpec.eo_bvadd.constant s8 hinv8 h64 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v28 h_v30 h_v31 dropping hinv8 s8
  store_step with Store.apply_rep s9 v32 a3 _ _ hinv9 h64 h_v32 h_a3 (by ns_tac) (by ns_tac) as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v28 h_v30 h_v31 dropping h_a3 h_v32 hinv9 s9 v32
  store_step with Store.apply_rep s10 v33 a2 _ _ hinv10 h64 h_v33 h_a2 (by ns_tac) (by ns_tac) as ⟨v34, s11, hinv11, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v28 h_v30 h_v31 dropping h_v33 hinv10 s10 v33
  step as ⟨e_v35, he_v35⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s11 e_v35 (by rw [he_v35]; rfl) h_v31 h_a1 h_v34 hinv11 h64 (hG.rem hrem) op_not_left_eo_bvadd as ⟨v35, s12, hinv12, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v28 h_v30 dropping h_v31 h_v34 he_v35 hinv11 e_v35 s11 v31 v34
  store_step with Store.apply_mk_rep s12 v30 v35 _ _ hinv12 h64 h_v30 h_v35 as ⟨v36, s13, hinv13, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v28 dropping h_v30 h_v35 hinv12 s12 v30 v35
  store_step with Store.apply_mk_rep s13 v28 v36 _ _ hinv13 h64 h_v28 h_v36 as ⟨v37, s14, hinv14, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 dropping h_v28 h_v36 hinv13 s13 v28 v36
  store_step with CtorSpec.eo_and.constant s14 hinv14 h64 as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 dropping hinv14 s14
  store_step with CtorSpec.eo_not.constant s15 hinv15 h64 as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 dropping hinv15 s15
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 dropping hinv16 s16
  store_step with CtorSpec.eo_bvadd.constant s17 hinv17 h64 as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 h_v40 dropping hinv17 s17
  store_step with CtorSpec.eo_bvadd.constant s18 hinv18 h64 as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 h_v40 h_v41 dropping hinv18 s18
  step as ⟨e_v43, he_v43⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s19 e_v43 (by rw [he_v43]; rfl) h_v42 h_a1 h_a2 hinv19 h64 (hG.rem hrem) op_not_left_eo_bvadd as ⟨v43, s20, hinv20, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 h_v40 h_v41 dropping h_v42 he_v43 hinv19 e_v43 s19 v42
  step as ⟨e_v44, he_v44⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v44 (by rw [he_v44]; rfl) h_v41 h_v43 hinv20 h64 (hG.rem hrem) op_not_left_eo_bvadd op_nil_apply_eo_bvadd as ⟨v44, s21, hinv21, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 h_v40 dropping h_v41 h_v43 he_v44 hinv20 e_v44 s20 v41 v43
  store_step with Store.apply_mk_rep s21 v40 v44 _ _ hinv21 h64 h_v40 h_v44 as ⟨v45, s22, hinv22, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 dropping h_v40 h_v44 hinv21 s21 v40 v44
  store_step with CtorSpec.eo_bvnot.constant s22 hinv22 h64 as ⟨v46, s23, hinv23, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v38 h_v39 h_v45 dropping hinv22 s22
  step as ⟨e_v47, he_v47⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s23 e_v47 (by rw [he_v47]; rfl) h_a4 hinv23 h64 as ⟨v47, s24, hinv24, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 h_v39 h_v45 h_v46 dropping h_a4 he_v47 hinv23 e_v47 s23
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v48, s25, hinv25, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 h_v39 h_v45 h_v46 h_v47 dropping hinv24 s24
  store_step with Store.apply_rep s25 v47 v48 _ _ hinv25 h64 h_v47 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s26, hinv26, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 h_v39 h_v45 h_v46 dropping h_v47 h_v48 hinv25 s25 v47 v48
  store_step with Store.apply_rep s26 v46 v49 _ _ hinv26 h64 h_v46 h_v49 (by ns_tac) (by ns_tac) as ⟨v50, s27, hinv27, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 h_v39 h_v45 dropping h_v46 h_v49 hinv26 s26 v46 v49
  store_step with Store.apply_mk_rep s27 v45 v50 _ _ hinv27 h64 h_v45 h_v50 as ⟨v51, s28, hinv28, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 h_v39 dropping h_v45 h_v50 hinv27 s27 v45 v50
  store_step with Store.apply_mk_rep s28 v39 v51 _ _ hinv28 h64 h_v39 h_v51 as ⟨v52, s29, hinv29, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v38 dropping h_v39 h_v51 hinv28 s28 v39 v51
  store_step with Store.apply_mk_rep s29 v38 v52 _ _ hinv29 h64 h_v38 h_v52 as ⟨v53, s30, hinv30, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 dropping h_v38 h_v52 hinv29 s29 v38 v52
  store_step with CtorSpec.eo_and.constant s30 hinv30 h64 as ⟨v54, s31, hinv31, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v53 dropping hinv30 s30
  store_step with CtorSpec.eo_not.constant s31 hinv31 h64 as ⟨v55, s32, hinv32, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v53 h_v54 dropping hinv31 s31
  store_step with CtorSpec.eo_bvult.constant s32 hinv32 h64 as ⟨v56, s33, hinv33, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v53 h_v54 h_v55 dropping hinv32 s32
  store_step with CtorSpec.eo_bvadd.constant s33 hinv33 h64 as ⟨v57, s34, hinv34, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v53 h_v54 h_v55 h_v56 dropping hinv33 s33
  store_step with CtorSpec.eo_bvadd.constant s34 hinv34 h64 as ⟨v58, s35, hinv35, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping hinv34 s34
  step as ⟨e_v59, he_v59⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s35 e_v59 (by rw [he_v59]; rfl) h_v58 h_a1 h_a2 hinv35 h64 (hG.rem hrem) op_not_left_eo_bvadd as ⟨v59, s36, hinv36, h_v59⟩ growing hG carrying h_a0 h_v37 h_v53 h_v54 h_v55 h_v56 h_v57 dropping h_a1 h_a2 h_v58 he_v59 hinv35 e_v59 s35 v58
  step as ⟨e_v60, he_v60⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s36 e_v60 (by rw [he_v60]; rfl) h_v57 h_v59 hinv36 h64 (hG.rem hrem) op_not_left_eo_bvadd op_nil_apply_eo_bvadd as ⟨v60, s37, hinv37, h_v60⟩ growing hG carrying h_a0 h_v37 h_v53 h_v54 h_v55 h_v56 dropping h_v57 h_v59 he_v60 hinv36 e_v60 s36 v57 v59
  store_step with Store.apply_mk_rep s37 v56 v60 _ _ hinv37 h64 h_v56 h_v60 as ⟨v61, s38, hinv38, h_v61⟩ growing hG carrying h_a0 h_v37 h_v53 h_v54 h_v55 dropping h_v56 h_v60 hinv37 s37 v56 v60
  store_step with Store.apply_mk_rep s38 v61 a0 _ _ hinv38 h64 h_v61 h_a0 as ⟨v62, s39, hinv39, h_v62⟩ growing hG carrying h_v37 h_v53 h_v54 h_v55 dropping h_a0 h_v61 hinv38 s38 v61
  store_step with Store.apply_mk_rep s39 v55 v62 _ _ hinv39 h64 h_v55 h_v62 as ⟨v63, s40, hinv40, h_v63⟩ growing hG carrying h_v37 h_v53 h_v54 dropping h_v55 h_v62 hinv39 s39 v55 v62
  store_step with Store.apply_mk_rep s40 v54 v63 _ _ hinv40 h64 h_v54 h_v63 as ⟨v64, s41, hinv41, h_v64⟩ growing hG carrying h_v37 h_v53 dropping h_v54 h_v63 hinv40 s40 v54 v63
  store_step with Store.literal_boolean_spec s41 true hinv41 h64 as ⟨v65, s42, hinv42, h_v65⟩ growing hG carrying h_v37 h_v53 h_v64 dropping hinv41 s41
  store_step with Store.apply_mk_rep s42 v64 v65 _ _ hinv42 h64 h_v64 h_v65 as ⟨v66, s43, hinv43, h_v66⟩ growing hG carrying h_v37 h_v53 dropping h_v64 h_v65 hinv42 s42 v64 v65
  store_step with Store.apply_mk_rep s43 v53 v66 _ _ hinv43 h64 h_v53 h_v66 as ⟨v67, s44, hinv44, h_v67⟩ growing hG carrying h_v37 dropping h_v53 h_v66 hinv43 s43 v53 v66
  store_step with Store.apply_mk_rep s44 v37 v67 _ _ hinv44 h64 h_v37 h_v67 as ⟨v68, s45, hinv45, h_v68⟩ growing hG carrying dropping h_v37 h_v67 hinv44 s44 v37 v67
  case_done hinv45 hG with h_v68 in EoCases.__eo_prog_bv_ult_add_one.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v18 hn_v19 hn_v21 hn_v22 hn_v25 hn_v26

/-- Case 0 of `$eo_prog_bv-ult-add-one`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_add_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_add_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s a0 a1 a2 a3 a4 a5 a6 = case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s a0 a1 a2 a3 a4 a5 a6 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_ult_add_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2dadd_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_bv_ult_add_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_add_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_add_one
  unfold EoCases.__eo_prog_bv_ult_add_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_add_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2dadd_2done.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2dadd_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_ult_add_one.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2dadd_2done.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fbv_2dult_2dadd_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2dadd_2done s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_add_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2dadd_2done_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2done s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_one.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_one.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_one.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_one.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_one.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_v4 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ult_one.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v11 h_v20 hinv4 s4 v11 v20
  pat_same v4 v21 with h_v4 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_ult_one.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 dropping h_v21 h_v4 hinv5 s5 v21 v4
  store_step with CtorSpec.eo_bvult.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_v22 dropping h_v23 hinv7 s7 v23
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s8 e_v25 (by rw [he_v25]; rfl) h_a1 hinv8 h64 as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_v22 h_v24 dropping he_v25 hinv8 e_v25 s8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 1#u32 (1) (by rfl) hinv9 h64 as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_v22 h_v24 h_v25 dropping hinv9 s9
  store_step with Store.apply_rep s10 v25 v26 _ _ hinv10 h64 h_v25 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_v22 h_v24 dropping h_v25 h_v26 hinv10 s10 v25 v26
  store_step with Store.apply_rep s11 v24 v27 _ _ hinv11 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_v22 dropping h_v24 h_v27 hinv11 s11 v24 v27
  store_step with Store.apply_rep s12 v22 v28 _ _ hinv12 h64 h_v22 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 dropping h_v22 h_v28 hinv12 s12 v22 v28
  store_step with CtorSpec.eo__3d.constant s13 hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_v29 dropping hinv13 s13
  store_step with Store.apply_rep s14 v30 a0 _ _ hinv14 h64 h_v30 h_a0 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a1 h_v29 dropping h_a0 h_v30 hinv14 s14 v30
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s15 e_v32 (by rw [he_v32]; rfl) h_a1 hinv15 h64 as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_v29 h_v31 dropping h_a1 he_v32 hinv15 e_v32 s15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_v29 h_v31 h_v32 dropping hinv16 s16
  store_step with Store.apply_rep s17 v32 v33 _ _ hinv17 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_v29 h_v31 dropping h_v32 h_v33 hinv17 s17 v32 v33
  store_step with Store.apply_rep s18 v31 v34 _ _ hinv18 h64 h_v31 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_v29 dropping h_v31 h_v34 hinv18 s18 v31 v34
  store_step with Store.apply_rep s19 v29 v35 _ _ hinv19 h64 h_v29 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying dropping h_v29 h_v35 hinv19 s19 v29 v35
  case_done hinv20 hG with h_v36 in EoCases.__eo_prog_bv_ult_one.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_bv-ult-one`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dult_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dult_2done s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_one.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_one.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dult_2done s a0 a1 a2 = case_0_eo__24eo_5fprog_5fbv_2dult_2done s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dult_2done case_0_eo__24eo_5fprog_5fbv_2dult_2done
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dult_2done_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ult_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_ult_one x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_one.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_one
  unfold EoCases.__eo_prog_bv_ult_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2dult_2done s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_one x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2done.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dult_2done_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ult_one.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2done.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2dult_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2done s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_one x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2done_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2dones s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_ones.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_ones.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2dones
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_ult_ones.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_same v7 a1 with h_v7 h_a1 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  pat_same v18 a2 with h_v18 h_a2 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_ult_ones.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v11 h_v20 hinv4 s4 v11 v20
  store_step with CtorSpec.eo_bvult.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping hinv5 s5
  store_step with Store.apply_rep s6 v22 a0 _ _ hinv6 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v22 hinv6 s6 v22
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s7 e_v24 (by rw [he_v24]; rfl) h_a2 hinv7 h64 as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v23 dropping he_v24 hinv7 e_v24 s7
  store_step with Store.apply_rep s8 v24 a1 _ _ hinv8 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v23 dropping h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v23 v25 _ _ hinv9 h64 h_v23 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 dropping h_v23 h_v25 hinv9 s9 v23 v25
  store_step with Store.apply_rep s10 v21 v26 _ _ hinv10 h64 h_v21 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v21 h_v26 hinv10 s10 v21 v26
  store_step with CtorSpec.eo_distinct.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_v27 dropping hinv11 s11
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s12 hinv12 h64 as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_v27 h_v28 dropping hinv12 s12
  store_step with Store.apply_rep s13 v29 a0 _ _ hinv13 h64 h_v29 h_a0 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_v27 h_v28 dropping h_v29 hinv13 s13 v29
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s14 hinv14 h64 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_v27 h_v28 h_v30 dropping hinv14 s14
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s15 e_v32 (by rw [he_v32]; rfl) h_a2 hinv15 h64 as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_v27 h_v28 h_v30 h_v31 dropping h_a2 he_v32 hinv15 e_v32 s15
  store_step with Store.apply_rep s16 v32 a1 _ _ hinv16 h64 h_v32 h_a1 (by ns_tac) (by ns_tac) as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_v27 h_v28 h_v30 h_v31 dropping h_a1 h_v32 hinv16 s16 v32
  store_step with Store.apply_rep s17 v31 v33 _ _ hinv17 h64 h_v31 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_v27 h_v28 h_v30 dropping h_v31 h_v33 hinv17 s17 v31 v33
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s18 hinv18 h64 as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_v27 h_v28 h_v30 h_v34 dropping hinv18 s18
  store_step with ih.eo__24eo_5ftypeof s19 a0 _ hinv19 h64 (hG.rem hrem) h_a0 as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_v27 h_v28 h_v30 h_v34 h_v35 dropping h_a0 hinv19 s19
  store_step with ih.eo__24eo_5fnil s20 v35 v36 _ _ hinv20 h64 (hG.rem hrem) h_v35 h_v36 as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_v27 h_v28 h_v30 h_v34 dropping h_v35 h_v36 hinv20 s20 v35 v36
  store_step with Store.apply_mk_rep s21 v34 v37 _ _ hinv21 h64 h_v34 h_v37 as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_v27 h_v28 h_v30 dropping h_v34 h_v37 hinv21 s21 v34 v37
  store_step with Store.apply_mk_rep s22 v30 v38 _ _ hinv22 h64 h_v30 h_v38 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_v27 h_v28 dropping h_v30 h_v38 hinv22 s22 v30 v38
  store_step with Store.apply_mk_rep s23 v28 v39 _ _ hinv23 h64 h_v28 h_v39 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_v27 dropping h_v28 h_v39 hinv23 s23 v28 v39
  store_step with Store.apply_mk_rep s24 v27 v40 _ _ hinv24 h64 h_v27 h_v40 as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying dropping h_v27 h_v40 hinv24 s24 v27 v40
  case_done hinv25 hG with h_v41 in EoCases.__eo_prog_bv_ult_ones.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_bv-ult-ones`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dult_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dult_2dones s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_ones.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_ones.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dult_2dones s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2dult_2dones s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dult_2dones case_0_eo__24eo_5fprog_5fbv_2dult_2dones
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dult_2dones_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_ult_ones` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2dones.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_ult_ones x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_ones.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_ones
  unfold EoCases.__eo_prog_bv_ult_ones.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dult_2dones s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_ones x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2dones.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2dones
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dult_2dones_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_ult_ones.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2dones_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2dones.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dult_2dones
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2dones s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_ones x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2dones_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_self.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_self.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2dself
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_bvult.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_v4 h_v5 hinv6 s6 v4 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_bv_ult_self.case_0 using hn_a0

/-- logos's `__eo_prog_bv_ult_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2dself.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_ult_self x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_self.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_self
  unfold EoCases.__eo_prog_bv_ult_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dult_2dself s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_self x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2dself.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dult_2dself_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_ult_self.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2dself.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dult_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2dself s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_self x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2dself_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_zero_1.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_zero_1.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvult.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s2 e_v2 (by rw [he_v2]; rfl) h_a1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping he_v2 hinv2 e_v2 s2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with CtorSpec.eo_not.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v7 dropping hinv8 s8
  store_step with CtorSpec.eo__3d.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v7 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v7 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v11 (by rw [he_v11]; rfl) h_a1 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v7 h_v8 h_v10 dropping h_a1 he_v11 hinv11 e_v11 s11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v7 h_v8 h_v10 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v11 v12 _ _ hinv13 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v7 h_v8 h_v10 dropping h_v11 h_v12 hinv13 s13 v11 v12
  store_step with Store.apply_rep s14 v10 v13 _ _ hinv14 h64 h_v10 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v7 h_v8 dropping h_v10 h_v13 hinv14 s14 v10 v13
  store_step with Store.apply_rep s15 v8 v14 _ _ hinv15 h64 h_v8 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v7 dropping h_v14 h_v8 hinv15 s15 v14 v8
  store_step with Store.apply_rep s16 v7 v15 _ _ hinv16 h64 h_v7 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v7 hinv16 s16 v15 v7
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bv_ult_zero_1.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ult_zero_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2dzero_2d1.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ult_zero_1 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_zero_1.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_zero_1
  unfold EoCases.__eo_prog_bv_ult_zero_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_zero_1 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2dzero_2d1.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ult_zero_1.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2dzero_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2dzero_2d1.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dult_2dzero_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_zero_1 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d1_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_ult_zero_2.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_ult_zero_2.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvult.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v2 dropping h_a1 he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv9 s9 v7 v8
  case_done hinv10 hG with h_v9 in EoCases.__eo_prog_bv_ult_zero_2.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_ult_zero_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dult_2dzero_2d2.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_ult_zero_2 x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_ult_zero_2.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_ult_zero_2
  unfold EoCases.__eo_prog_bv_ult_zero_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2 s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_ult_zero_2 x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dult_2dzero_2d2.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_ult_zero_2.case_0

theorem eo__24eo_5fprog_5fbv_2dult_2dzero_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dult_2dzero_2d2.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dult_2dzero_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2 s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_ult_zero_2 x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dult_2dzero_2d2_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 4200000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dumulo_2delim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_umulo_elim.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_umulo_elim.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dumulo_2delim
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  store_step with CtorSpec.eo_bvumulo.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  store_step with ih.eo__24eo_5ftypeof s2 v12 _ hinv2 h64 (hG.rem hrem) h_v12 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with ih.eo__24bv_5fbitwidth s3 v14 _ hinv3 h64 (hG.rem hrem) h_v14 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v14 hinv3 s3 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping hinv4 s4
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_eq s5 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v15 h_v16 he_v17 hinv5 e_v17 s5 v15 v16
  have h_ite_v144 := (show if_11_eo__24eo_5fprog_5fbv_2dumulo_2delim s6 v17 v12 v9 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_11_eo__24eo_5fprog_5fbv_2dumulo_2delim
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
    · ite_branch hbv_18
      store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v17 v17
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_18 h_v18)
    · ite_branch hbv_18
      store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v17 v17
      store_step with ih.eo__24eo_5ftypeof s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping
      store_step with ih.eo__24bv_5fbitwidth s8 v20 _ hinv8 h64 (hG.rem hrem) h_v20 as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping h_v20 v20
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s9 1#u32 (-1) (by rfl) hinv9 h64 as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v21 dropping
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_add s10 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv10 h64 as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping h_v21 h_v22 he_v23 e_v23 v21 v22
      store_step with ih.eo__24eo_5ftypeof s11 v12 _ hinv11 h64 (hG.rem hrem) h_v12 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v23 dropping
      store_step with ih.eo__24bv_5fbitwidth s12 v24 _ hinv12 h64 (hG.rem hrem) h_v24 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v23 dropping h_v24 v24
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s13 1#u32 (-1) (by rfl) hinv13 h64 as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v23 h_v25 dropping
      step as ⟨e_v27, he_v27⟩
      store_step with Store.builtin_spec_add s14 e_v27 (by rw [he_v27]; rfl) h_v25 h_v26 hinv14 h64 as ⟨v27, s15, hinv15, h_v27⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v23 dropping h_v25 h_v26 he_v27 e_v27 v25 v26
      step as ⟨e_v28, he_v28⟩
      store_step with CtorSpec.eo_extract.construct s15 e_v28 (by rw [he_v28]; rfl) h_v23 h_v27 hinv15 h64 as ⟨v28, s16, hinv16, h_v28⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping h_v23 h_v27 he_v28 hinv15 e_v28 s15 v23 v27
      store_step with Store.apply_mk_rep s16 v28 v12 _ _ hinv16 h64 h_v28 h_v12 as ⟨v29, s17, hinv17, h_v29⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping h_v28 hinv16 s16 v28
      store_step with CtorSpec.eo_bvor.constant s17 hinv17 h64 as ⟨v30, s18, hinv18, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 dropping hinv17 s17
      store_step with ih.eo__24eo_5ftypeof s18 v12 _ hinv18 h64 (hG.rem hrem) h_v12 as ⟨v31, s19, hinv19, h_v31⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 dropping hinv18 s18
      store_step with ih.eo__24bv_5fbitwidth s19 v31 _ hinv19 h64 (hG.rem hrem) h_v31 as ⟨v32, s20, hinv20, h_v32⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 dropping h_v31 hinv19 s19 v31
      store_step with ih.eo__24eo_5ftypeof s20 v12 _ hinv20 h64 (hG.rem hrem) h_v12 as ⟨v33, s21, hinv21, h_v33⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v32 dropping hinv20 s20
      store_step with ih.eo__24bv_5fbitwidth s21 v33 _ hinv21 h64 (hG.rem hrem) h_v33 as ⟨v34, s22, hinv22, h_v34⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v32 dropping h_v33 hinv21 s21 v33
      step as ⟨e_v35, he_v35⟩
      store_step with CtorSpec.eo_extract.construct s22 e_v35 (by rw [he_v35]; rfl) h_v32 h_v34 hinv22 h64 as ⟨v35, s23, hinv23, h_v35⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 dropping h_v32 h_v34 he_v35 hinv22 e_v35 s22 v32 v34
      store_step with CtorSpec.eo_bvmul.constant s23 hinv23 h64 as ⟨v36, s24, hinv24, h_v36⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 dropping hinv23 s23
      store_step with CtorSpec.eo_concat.constant s24 hinv24 h64 as ⟨v37, s25, hinv25, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 dropping hinv24 s24
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s25 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv25 h64 as ⟨v38, s26, hinv26, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 h_v37 dropping hinv25 s25
      store_step with Store.apply_rep s26 v37 v38 _ _ hinv26 h64 h_v37 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s27, hinv27, h_v39⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 dropping h_v37 h_v38 hinv26 s26 v37 v38
      store_step with CtorSpec.eo_concat.constant s27 hinv27 h64 as ⟨v40, s28, hinv28, h_v40⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 h_v39 dropping hinv27 s27
      store_step with Store.apply_rep s28 v40 v12 _ _ hinv28 h64 h_v40 h_v12 (by ns_tac) (by ns_tac) as ⟨v41, s29, hinv29, h_v41⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 h_v39 dropping h_v40 hinv28 s28 v40
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s29 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv29 h64 as ⟨v42, s30, hinv30, h_v42⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 h_v39 h_v41 dropping hinv29 s29
      store_step with Store.apply_rep s30 v41 v42 _ _ hinv30 h64 h_v41 h_v42 (by ns_tac) (by ns_tac) as ⟨v43, s31, hinv31, h_v43⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 h_v39 dropping h_v41 h_v42 hinv30 s30 v41 v42
      store_step with Store.apply_rep s31 v39 v43 _ _ hinv31 h64 h_v39 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s32, hinv32, h_v44⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v36 dropping h_v39 h_v43 hinv31 s31 v39 v43
      store_step with Store.apply_rep s32 v36 v44 _ _ hinv32 h64 h_v36 h_v44 (by ns_tac) (by ns_tac) as ⟨v45, s33, hinv33, h_v45⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 dropping h_v36 h_v44 hinv32 s32 v36 v44
      store_step with CtorSpec.eo_bvmul.constant s33 hinv33 h64 as ⟨v46, s34, hinv34, h_v46⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 dropping hinv33 s33
      store_step with CtorSpec.eo_concat.constant s34 hinv34 h64 as ⟨v47, s35, hinv35, h_v47⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 dropping hinv34 s34
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s35 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv35 h64 as ⟨v48, s36, hinv36, h_v48⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 h_v47 dropping hinv35 s35
      store_step with Store.apply_rep s36 v47 v48 _ _ hinv36 h64 h_v47 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s37, hinv37, h_v49⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 dropping h_v47 h_v48 hinv36 s36 v47 v48
      store_step with CtorSpec.eo_concat.constant s37 hinv37 h64 as ⟨v50, s38, hinv38, h_v50⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 h_v49 dropping hinv37 s37
      store_step with Store.apply_rep s38 v50 v9 _ _ hinv38 h64 h_v50 h_v9 (by ns_tac) (by ns_tac) as ⟨v51, s39, hinv39, h_v51⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 h_v49 dropping h_v50 hinv38 s38 v50
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s39 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv39 h64 as ⟨v52, s40, hinv40, h_v52⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 h_v49 h_v51 dropping hinv39 s39
      store_step with Store.apply_rep s40 v51 v52 _ _ hinv40 h64 h_v51 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s41, hinv41, h_v53⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 h_v49 dropping h_v51 h_v52 hinv40 s40 v51 v52
      store_step with Store.apply_rep s41 v49 v53 _ _ hinv41 h64 h_v49 h_v53 (by ns_tac) (by ns_tac) as ⟨v54, s42, hinv42, h_v54⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v46 dropping h_v49 h_v53 hinv41 s41 v49 v53
      store_step with Store.apply_rep s42 v46 v54 _ _ hinv42 h64 h_v46 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s43, hinv43, h_v55⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 dropping h_v46 h_v54 hinv42 s42 v46 v54
      store_step with CtorSpec.eo_bvmul.constant s43 hinv43 h64 as ⟨v56, s44, hinv44, h_v56⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 dropping hinv43 s43
      store_step with CtorSpec.eo_concat.constant s44 hinv44 h64 as ⟨v57, s45, hinv45, h_v57⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 dropping hinv44 s44
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s45 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv45 h64 as ⟨v58, s46, hinv46, h_v58⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 h_v57 dropping hinv45 s45
      store_step with Store.apply_rep s46 v57 v58 _ _ hinv46 h64 h_v57 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s47, hinv47, h_v59⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 dropping h_v57 h_v58 hinv46 s46 v57 v58
      store_step with CtorSpec.eo_concat.constant s47 hinv47 h64 as ⟨v60, s48, hinv48, h_v60⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 h_v59 dropping hinv47 s47
      store_step with Store.apply_rep s48 v60 v12 _ _ hinv48 h64 h_v60 h_v12 (by ns_tac) (by ns_tac) as ⟨v61, s49, hinv49, h_v61⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 h_v59 dropping h_v60 hinv48 s48 v60
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s49 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv49 h64 as ⟨v62, s50, hinv50, h_v62⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 h_v59 h_v61 dropping hinv49 s49
      store_step with Store.apply_rep s50 v61 v62 _ _ hinv50 h64 h_v61 h_v62 (by ns_tac) (by ns_tac) as ⟨v63, s51, hinv51, h_v63⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 h_v59 dropping h_v61 h_v62 hinv50 s50 v61 v62
      store_step with Store.apply_rep s51 v59 v63 _ _ hinv51 h64 h_v59 h_v63 (by ns_tac) (by ns_tac) as ⟨v64, s52, hinv52, h_v64⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 dropping h_v59 h_v63 hinv51 s51 v59 v63
      store_step with ih.eo__24eo_5ftypeof s52 v64 _ hinv52 h64 (hG.rem hrem) h_v64 as ⟨v65, s53, hinv53, h_v65⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 h_v56 dropping h_v64 hinv52 s52 v64
      store_step with ih.eo__24eo_5fnil s53 v56 v65 _ _ hinv53 h64 (hG.rem hrem) h_v56 h_v65 as ⟨v66, s54, hinv54, h_v66⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 h_v55 dropping h_v56 h_v65 hinv53 s53 v56 v65
      store_step with Store.apply_mk_rep s54 v55 v66 _ _ hinv54 h64 h_v55 h_v66 as ⟨v67, s55, hinv55, h_v67⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 h_v45 dropping h_v55 h_v66 hinv54 s54 v55 v66
      store_step with Store.apply_mk_rep s55 v45 v67 _ _ hinv55 h64 h_v45 h_v67 as ⟨v68, s56, hinv56, h_v68⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 h_v35 dropping h_v45 h_v67 hinv55 s55 v45 v67
      store_step with Store.apply_mk_rep s56 v35 v68 _ _ hinv56 h64 h_v35 h_v68 as ⟨v69, s57, hinv57, h_v69⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v30 dropping h_v35 h_v68 hinv56 s56 v35 v68
      store_step with Store.apply_mk_rep s57 v30 v69 _ _ hinv57 h64 h_v30 h_v69 as ⟨v70, s58, hinv58, h_v70⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 dropping h_v30 h_v69 hinv57 s57 v30 v69
      store_step with CtorSpec.eo_bvor.constant s58 hinv58 h64 as ⟨v71, s59, hinv59, h_v71⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 dropping hinv58 s58
      store_step with ih.eo__24eo_5ftypeof s59 v12 _ hinv59 h64 (hG.rem hrem) h_v12 as ⟨v72, s60, hinv60, h_v72⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 dropping hinv59 s59
      store_step with ih.eo__24bv_5fbitwidth s60 v72 _ hinv60 h64 (hG.rem hrem) h_v72 as ⟨v73, s61, hinv61, h_v73⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 dropping h_v72 hinv60 s60 v72
      store_step with ih.eo__24eo_5ftypeof s61 v12 _ hinv61 h64 (hG.rem hrem) h_v12 as ⟨v74, s62, hinv62, h_v74⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v73 dropping hinv61 s61
      store_step with ih.eo__24bv_5fbitwidth s62 v74 _ hinv62 h64 (hG.rem hrem) h_v74 as ⟨v75, s63, hinv63, h_v75⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v73 dropping h_v74 hinv62 s62 v74
      step as ⟨e_v76, he_v76⟩
      store_step with CtorSpec.eo_extract.construct s63 e_v76 (by rw [he_v76]; rfl) h_v73 h_v75 hinv63 h64 as ⟨v76, s64, hinv64, h_v76⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 dropping h_v73 h_v75 he_v76 hinv63 e_v76 s63 v73 v75
      store_step with CtorSpec.eo_bvmul.constant s64 hinv64 h64 as ⟨v77, s65, hinv65, h_v77⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 dropping hinv64 s64
      store_step with CtorSpec.eo_concat.constant s65 hinv65 h64 as ⟨v78, s66, hinv66, h_v78⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 dropping hinv65 s65
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s66 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv66 h64 as ⟨v79, s67, hinv67, h_v79⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 h_v78 dropping hinv66 s66
      store_step with Store.apply_rep s67 v78 v79 _ _ hinv67 h64 h_v78 h_v79 (by ns_tac) (by ns_tac) as ⟨v80, s68, hinv68, h_v80⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 dropping h_v78 h_v79 hinv67 s67 v78 v79
      store_step with CtorSpec.eo_concat.constant s68 hinv68 h64 as ⟨v81, s69, hinv69, h_v81⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 h_v80 dropping hinv68 s68
      store_step with Store.apply_rep s69 v81 v12 _ _ hinv69 h64 h_v81 h_v12 (by ns_tac) (by ns_tac) as ⟨v82, s70, hinv70, h_v82⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 h_v80 dropping h_v81 hinv69 s69 v81
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s70 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv70 h64 as ⟨v83, s71, hinv71, h_v83⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 h_v80 h_v82 dropping hinv70 s70
      store_step with Store.apply_rep s71 v82 v83 _ _ hinv71 h64 h_v82 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s72, hinv72, h_v84⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 h_v80 dropping h_v82 h_v83 hinv71 s71 v82 v83
      store_step with Store.apply_rep s72 v80 v84 _ _ hinv72 h64 h_v80 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s73, hinv73, h_v85⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v77 dropping h_v80 h_v84 hinv72 s72 v80 v84
      store_step with Store.apply_rep s73 v77 v85 _ _ hinv73 h64 h_v77 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s74, hinv74, h_v86⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 dropping h_v77 h_v85 hinv73 s73 v77 v85
      store_step with CtorSpec.eo_bvmul.constant s74 hinv74 h64 as ⟨v87, s75, hinv75, h_v87⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 dropping hinv74 s74
      store_step with CtorSpec.eo_concat.constant s75 hinv75 h64 as ⟨v88, s76, hinv76, h_v88⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 dropping hinv75 s75
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s76 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv76 h64 as ⟨v89, s77, hinv77, h_v89⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 h_v88 dropping hinv76 s76
      store_step with Store.apply_rep s77 v88 v89 _ _ hinv77 h64 h_v88 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s78, hinv78, h_v90⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 dropping h_v88 h_v89 hinv77 s77 v88 v89
      store_step with CtorSpec.eo_concat.constant s78 hinv78 h64 as ⟨v91, s79, hinv79, h_v91⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 h_v90 dropping hinv78 s78
      store_step with Store.apply_rep s79 v91 v9 _ _ hinv79 h64 h_v91 h_v9 (by ns_tac) (by ns_tac) as ⟨v92, s80, hinv80, h_v92⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 h_v90 dropping h_v91 hinv79 s79 v91
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s80 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv80 h64 as ⟨v93, s81, hinv81, h_v93⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 h_v90 h_v92 dropping hinv80 s80
      store_step with Store.apply_rep s81 v92 v93 _ _ hinv81 h64 h_v92 h_v93 (by ns_tac) (by ns_tac) as ⟨v94, s82, hinv82, h_v94⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 h_v90 dropping h_v92 h_v93 hinv81 s81 v92 v93
      store_step with Store.apply_rep s82 v90 v94 _ _ hinv82 h64 h_v90 h_v94 (by ns_tac) (by ns_tac) as ⟨v95, s83, hinv83, h_v95⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v87 dropping h_v90 h_v94 hinv82 s82 v90 v94
      store_step with Store.apply_rep s83 v87 v95 _ _ hinv83 h64 h_v87 h_v95 (by ns_tac) (by ns_tac) as ⟨v96, s84, hinv84, h_v96⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 dropping h_v87 h_v95 hinv83 s83 v87 v95
      store_step with CtorSpec.eo_bvmul.constant s84 hinv84 h64 as ⟨v97, s85, hinv85, h_v97⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 dropping hinv84 s84
      store_step with CtorSpec.eo_concat.constant s85 hinv85 h64 as ⟨v98, s86, hinv86, h_v98⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 dropping hinv85 s85
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s86 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv86 h64 as ⟨v99, s87, hinv87, h_v99⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 h_v98 dropping hinv86 s86
      store_step with Store.apply_rep s87 v98 v99 _ _ hinv87 h64 h_v98 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s88, hinv88, h_v100⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 dropping h_v98 h_v99 hinv87 s87 v98 v99
      store_step with CtorSpec.eo_concat.constant s88 hinv88 h64 as ⟨v101, s89, hinv89, h_v101⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 h_v100 dropping hinv88 s88
      store_step with Store.apply_rep s89 v101 v12 _ _ hinv89 h64 h_v101 h_v12 (by ns_tac) (by ns_tac) as ⟨v102, s90, hinv90, h_v102⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 h_v100 dropping h_v101 hinv89 s89 v101
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s90 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv90 h64 as ⟨v103, s91, hinv91, h_v103⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 h_v100 h_v102 dropping hinv90 s90
      store_step with Store.apply_rep s91 v102 v103 _ _ hinv91 h64 h_v102 h_v103 (by ns_tac) (by ns_tac) as ⟨v104, s92, hinv92, h_v104⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 h_v100 dropping h_v102 h_v103 hinv91 s91 v102 v103
      store_step with Store.apply_rep s92 v100 v104 _ _ hinv92 h64 h_v100 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s93, hinv93, h_v105⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 dropping h_v100 h_v104 hinv92 s92 v100 v104
      store_step with ih.eo__24eo_5ftypeof s93 v105 _ hinv93 h64 (hG.rem hrem) h_v105 as ⟨v106, s94, hinv94, h_v106⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 h_v97 dropping h_v105 hinv93 s93 v105
      store_step with ih.eo__24eo_5fnil s94 v97 v106 _ _ hinv94 h64 (hG.rem hrem) h_v97 h_v106 as ⟨v107, s95, hinv95, h_v107⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 h_v96 dropping h_v106 h_v97 hinv94 s94 v106 v97
      store_step with Store.apply_mk_rep s95 v96 v107 _ _ hinv95 h64 h_v96 h_v107 as ⟨v108, s96, hinv96, h_v108⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 h_v86 dropping h_v107 h_v96 hinv95 s95 v107 v96
      store_step with Store.apply_mk_rep s96 v86 v108 _ _ hinv96 h64 h_v86 h_v108 as ⟨v109, s97, hinv97, h_v109⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 h_v76 dropping h_v108 h_v86 hinv96 s96 v108 v86
      store_step with Store.apply_mk_rep s97 v76 v109 _ _ hinv97 h64 h_v76 h_v109 as ⟨v110, s98, hinv98, h_v110⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 dropping h_v109 h_v76 hinv97 s97 v109 v76
      store_step with ih.eo__24eo_5ftypeof s98 v110 _ hinv98 h64 (hG.rem hrem) h_v110 as ⟨v111, s99, hinv99, h_v111⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 h_v71 dropping h_v110 hinv98 s98 v110
      store_step with ih.eo__24eo_5fnil s99 v71 v111 _ _ hinv99 h64 (hG.rem hrem) h_v71 h_v111 as ⟨v112, s100, hinv100, h_v112⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v70 dropping h_v111 h_v71 hinv99 s99 v111 v71
      store_step with Store.apply_mk_rep s100 v70 v112 _ _ hinv100 h64 h_v70 h_v112 as ⟨v113, s101, hinv101, h_v113⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 dropping h_v112 h_v70 hinv100 s100 v112 v70
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s101 1#u32 (1) (by rfl) hinv101 h64 as ⟨v114, s102, hinv102, h_v114⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping hinv101 s101
      store_step with ih.eo__24eo_5ftypeof s102 v12 _ hinv102 h64 (hG.rem hrem) h_v12 as ⟨v115, s103, hinv103, h_v115⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v114 dropping hinv102 s102
      store_step with ih.eo__24bv_5fbitwidth s103 v115 _ hinv103 h64 (hG.rem hrem) h_v115 as ⟨v116, s104, hinv104, h_v116⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v114 dropping h_v115 hinv103 s103 v115
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s104 1#u32 (-1) (by rfl) hinv104 h64 as ⟨v117, s105, hinv105, h_v117⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v114 h_v116 dropping hinv104 s104
      step as ⟨e_v118, he_v118⟩
      store_step with Store.builtin_spec_add s105 e_v118 (by rw [he_v118]; rfl) h_v116 h_v117 hinv105 h64 as ⟨v118, s106, hinv106, h_v118⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v114 dropping h_v116 h_v117 he_v118 hinv105 e_v118 s105 v116 v117
      step as ⟨e_v119, he_v119⟩
      store_step with Store.builtin_spec_add s106 e_v119 (by rw [he_v119]; rfl) h_v114 h_v118 hinv106 h64 as ⟨v119, s107, hinv107, h_v119⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v114 h_v118 he_v119 hinv106 e_v119 s106 v114 v118
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s107 1#u32 (-1) (by rfl) hinv107 h64 as ⟨v120, s108, hinv108, h_v120⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v119 dropping hinv107 s107
      step as ⟨e_v121, he_v121⟩
      store_step with Store.builtin_spec_add s108 e_v121 (by rw [he_v121]; rfl) h_v119 h_v120 hinv108 h64 as ⟨v121, s109, hinv109, h_v121⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v119 h_v120 he_v121 hinv108 e_v121 s108 v119 v120
      step as ⟨e_v122, he_v122⟩
      store_step with Store.builtin_spec_is_neg s109 e_v122 (by rw [he_v122]; rfl) h_v121 hinv109 h64 as ⟨v122, s110, hinv110, h_v122⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v121 he_v122 hinv109 e_v122 s109 v121
      store_step with Store.literal_boolean_spec s110 false hinv110 h64 as ⟨v123, s111, hinv111, h_v123⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v122 dropping hinv110 s110
      have h_req_v137 := (show requires_1_eo__24eo_5fprog_5fbv_2dumulo_2delim s111 v122 v123 v12 ⦃ r s' => s'.Inv ∧ s111.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_1_eo__24eo_5fprog_5fbv_2dumulo_2delim
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s111
        req_same v122 v123 with h_v122 h_v123 using hinv111 hG
        req_stuck h_v122 as hq_v122 using hinv111 hG
        store_step with CtorSpec.eo__40_40TypedList_2econs.constant s111 hinv111 h64 as ⟨v124, s112, hinv112, h_v124⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v122 h_v123 hinv111 s111 v122 v123
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s112 0#u32 (0) (by rfl) hinv112 h64 as ⟨v125, s113, hinv113, h_v125⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 dropping hinv112 s112
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s113 1#u32 (1) (by rfl) hinv113 h64 as ⟨v126, s114, hinv114, h_v126⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 dropping hinv113 s113
        store_step with ih.eo__24eo_5ftypeof s114 v12 _ hinv114 h64 (hG.rem hrem) h_v12 as ⟨v127, s115, hinv115, h_v127⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 h_v126 dropping hinv114 s114
        store_step with ih.eo__24bv_5fbitwidth s115 v127 _ hinv115 h64 (hG.rem hrem) h_v127 as ⟨v128, s116, hinv116, h_v128⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 h_v126 dropping h_v127 hinv115 s115 v127
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s116 1#u32 (-1) (by rfl) hinv116 h64 as ⟨v129, s117, hinv117, h_v129⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 h_v126 h_v128 dropping hinv116 s116
        step as ⟨e_v130, he_v130⟩
        store_step with Store.builtin_spec_add s117 e_v130 (by rw [he_v130]; rfl) h_v128 h_v129 hinv117 h64 as ⟨v130, s118, hinv118, h_v130⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 h_v126 dropping h_v128 h_v129 he_v130 hinv117 e_v130 s117 v128 v129
        step as ⟨e_v131, he_v131⟩
        store_step with Store.builtin_spec_add s118 e_v131 (by rw [he_v131]; rfl) h_v126 h_v130 hinv118 h64 as ⟨v131, s119, hinv119, h_v131⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 dropping h_v126 h_v130 he_v131 hinv118 e_v131 s118 v126 v130
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_neg_u32_spec s119 1#u32 (-1) (by rfl) hinv119 h64 as ⟨v132, s120, hinv120, h_v132⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 h_v131 dropping hinv119 s119
        step as ⟨e_v133, he_v133⟩
        store_step with Store.builtin_spec_add s120 e_v133 (by rw [he_v133]; rfl) h_v131 h_v132 hinv120 h64 as ⟨v133, s121, hinv121, h_v133⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v124 h_v125 dropping h_v131 h_v132 he_v133 hinv120 e_v133 s120 v131 v132
        step as ⟨e_v134, he_v134⟩
        store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s121 e_v134 (by rw [he_v134]; rfl) h_v124 h_v125 h_v133 hinv121 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v134, s122, hinv122, h_v134⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v124 h_v125 h_v133 he_v134 hinv121 e_v134 s121 v124 v125 v133
        try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
        store_step with Store.literal_int_u32_spec s122 1#u32 (1) (by rfl) hinv122 h64 as ⟨v135, s123, hinv123, h_v135⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v134 dropping hinv122 s122
        store_step with ih.eo__24iota_5frec s123 v134 v135 _ _ hinv123 h64 (hG.rem hrem) h_v134 h_v135 as ⟨v136, s124, hinv124, h_v136⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_v134 h_v135 hinv123 s123 v134 v135
        req_done hinv124 hG with h_v136 using hq_v122)
      store_step with h_req_v137 as ⟨v137, s125, hinv125, h_v137⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 dropping h_req_v137 h_v122 h_v123 hinv111 s111 v122 v123
      store_step with ih.eo__24eo_5ftypeof s125 v12 _ hinv125 h64 (hG.rem hrem) h_v12 as ⟨v138, s126, hinv126, h_v138⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v137 dropping hinv125 s125
      store_step with ih.eo__24bv_5fbitwidth s126 v138 _ hinv126 h64 (hG.rem hrem) h_v138 as ⟨v139, s127, hinv127, h_v139⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 h_v29 h_v113 h_v137 dropping h_v138 hinv126 s126 v138
      store_step with ih.eo__24bv_5fumulo_5felim_5frec s127 v12 v9 v29 v113 v137 v139 _ _ _ _ _ _ hinv127 h64 (hG.rem hrem) h_v12 h_v9 h_v29 h_v113 h_v137 h_v139 as ⟨v140, s128, hinv128, h_v140⟩ growing hG carrying h_v2 h_v9 h_v12 h_v19 dropping h_v113 h_v137 h_v139 h_v29 hinv127 s127 v113 v137 v139 v29
      store_step with Store.apply_mk_rep s128 v19 v140 _ _ hinv128 h64 h_v19 h_v140 as ⟨v141, s129, hinv129, h_v141⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v140 h_v19 hinv128 s128 v140 v19
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s129 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv129 h64 as ⟨v142, s130, hinv130, h_v142⟩ growing hG carrying h_v2 h_v9 h_v12 h_v141 dropping hinv129 s129
      store_step with Store.apply_mk_rep s130 v141 v142 _ _ hinv130 h64 h_v141 h_v142 as ⟨v143, s131, hinv131, h_v143⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v141 h_v142 hinv130 s130 v141 v142
      ite_done hinv131 hG with (eo_ite_false_rep _ hx_18 h_v143)
    · ite_branch hbv_18
      ite_stuck hinv6 hG with hx_18)
  store_step with h_ite_v144 as ⟨v144, s7, hinv7, h_v144⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_ite_v144 h_v17 hinv6 s6 v17
  have h_req_v151 := (show requires_12_eo__24eo_5fprog_5fbv_2dumulo_2delim s7 v144 v2 v12 v9 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_12_eo__24eo_5fprog_5fbv_2dumulo_2delim
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v144 v2 with h_v144 h_v2 using hinv7 hG
    req_stuck h_v144 as hq_v144 using hinv7 hG
    store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v145, s8, hinv8, h_v145⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v144 hinv7 s7 v144
    store_step with CtorSpec.eo_bvumulo.constant s8 hinv8 h64 as ⟨v146, s9, hinv9, h_v146⟩ growing hG carrying h_v2 h_v9 h_v12 h_v145 dropping hinv8 s8
    store_step with Store.apply_rep s9 v146 v12 _ _ hinv9 h64 h_v146 h_v12 (by ns_tac) (by ns_tac) as ⟨v147, s10, hinv10, h_v147⟩ growing hG carrying h_v2 h_v9 h_v145 dropping h_v12 h_v146 hinv9 s9 v12 v146
    store_step with Store.apply_rep s10 v147 v9 _ _ hinv10 h64 h_v147 h_v9 (by ns_tac) (by ns_tac) as ⟨v148, s11, hinv11, h_v148⟩ growing hG carrying h_v2 h_v145 dropping h_v147 h_v9 hinv10 s10 v147 v9
    store_step with Store.apply_rep s11 v145 v148 _ _ hinv11 h64 h_v145 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s12, hinv12, h_v149⟩ growing hG carrying h_v2 dropping h_v145 h_v148 hinv11 s11 v145 v148
    store_step with Store.apply_rep s12 v149 v2 _ _ hinv12 h64 h_v149 h_v2 (by ns_tac) (by ns_tac) as ⟨v150, s13, hinv13, h_v150⟩ growing hG carrying dropping h_v149 h_v2 hinv12 s12 v149 v2
    req_done hinv13 hG with h_v150 using hq_v144)
  store_step with h_req_v151 as ⟨v151, s14, hinv14, h_v151⟩ growing hG carrying dropping h_req_v151 h_v12 h_v144 h_v2 h_v9 hinv7 s7 v12 v144 v2 v9
  case_done hinv14 hG with h_v151 in EoCases.__eo_prog_bv_umulo_elim.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 0 of `$eo_prog_bv-umulo-elim`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dumulo_2delim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_umulo_elim.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_umulo_elim.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fbv_2dumulo_2delim
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_bv_umulo_elim.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_bv_umulo_elim` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dumulo_2delim.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_umulo_elim x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_umulo_elim.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_umulo_elim
  unfold EoCases.__eo_prog_bv_umulo_elim.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dumulo_2delim s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_umulo_elim x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dumulo_2delim.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dumulo_2delim
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_umulo_elim.case_0

theorem eo__24eo_5fprog_5fbv_2dumulo_2delim_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dumulo_2delim.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dumulo_2delim
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dumulo_2delim s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_umulo_elim x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dumulo_2delim_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2durem_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2durem_2done s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_urem_one.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_urem_one.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2durem_2done
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvurem.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v1 hinv2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s3 e_v3 (by rw [he_v3]; rfl) h_a1 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 h_v2 dropping he_v3 hinv3 e_v3 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 h_v2 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 h_v0 h_v2 dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with Store.apply_rep s6 v2 v5 _ _ hinv6 h64 h_v2 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_v0 dropping h_v2 h_v5 hinv6 s6 v2 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 dropping h_v0 h_v6 hinv7 s7 v0 v6
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s8 e_v8 (by rw [he_v8]; rfl) h_a1 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping h_a1 he_v8 hinv8 e_v8 s8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by rfl) hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v7 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v7 dropping h_v8 h_v9 hinv10 s10 v8 v9
  store_step with Store.apply_rep s11 v7 v10 _ _ hinv11 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying dropping h_v10 h_v7 hinv11 s11 v10 v7
  case_done hinv12 hG with h_v11 in EoCases.__eo_prog_bv_urem_one.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_urem_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2durem_2done.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_urem_one x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_urem_one.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_urem_one
  unfold EoCases.__eo_prog_bv_urem_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2durem_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2durem_2done s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_urem_one x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2durem_2done.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2durem_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2durem_2done_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_urem_one.case_0

theorem eo__24eo_5fprog_5fbv_2durem_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2durem_2done.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2durem_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2durem_2done s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_urem_one x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2durem_2done_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo_int_2eispow2.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_a8 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v15, x_v15, h_v15⟩ else hinv3 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v15 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v20 h_v21 dropping h_a6 h_v13 h_v15 h_v17 h_v4 hinv3 s3 v13 v15 v17 v4
  pat_same v20 v22 with h_v20 h_v22 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3e.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v25 h_v27 h_v28 dropping h_v20 h_v21 h_v22 h_v24 hinv4 s4 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v28 a1 with h_v28 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 h_v25 dropping h_v27 h_v28 h_v29 hinv5 s5 v27 v28 v29
  pat_same v25 v30 with h_v25 h_v30 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_a8 h_v18 dropping h_v25 h_v30 hinv6 s6 v25 v30
  pat_same v18 v31 with h_v18 h_v31 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v33, x_v33, h_v33⟩ else hinv7 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v33 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v40, s8, hinv8, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v36 h_v38 h_v39 dropping h_a7 h_v18 h_v31 h_v33 h_v35 hinv7 s7 v18 v31 v33 v35
  pat_same v38 v40 with h_v38 h_v40 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v39 a3 with h_v39 h_a3 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v36 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__2d.constant s8 hinv8 h64 as ⟨v47, s9, hinv9, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v43 h_v45 h_v46 dropping h_v36 h_v38 h_v39 h_v40 h_v42 hinv8 s8 v36 v38 v39 v40 v42
  pat_same v45 v47 with h_v45 h_v47 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v46 a2 with h_v46 h_a2 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v43 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a8 h_v49 h_v50 dropping h_v43 h_v45 h_v46 h_v47 hinv9 s9 v43 v45 v46 v47
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v50 a1 with h_v50 h_a1 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v53, x_v53, h_v53⟩ else hinv10 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v53 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v55 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s10 hinv10 h64 as ⟨v60, s11, hinv11, h_v60⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v56 h_v58 h_v59 dropping h_a8 h_v49 h_v50 h_v51 h_v53 h_v55 hinv10 s10 v49 v50 v51 v53 v55
  pat_same v58 v60 with h_v58 h_v60 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v59 a4 with h_v59 h_a4 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v56 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v67, s12, hinv12, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v65 h_v66 dropping h_v56 h_v58 h_v59 h_v60 h_v62 hinv11 s11 v56 v58 v59 v60 v62
  pat_same v65 v67 with h_v65 h_v67 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo_int_2elog2.constant s12 hinv12 h64 as ⟨v71, s13, hinv13, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 h_v69 h_v70 dropping h_v65 h_v66 h_v67 hinv12 s12 v65 v66 v67
  pat_same v69 v71 with h_v69 h_v71 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  pat_same v70 a1 with h_v70 h_a1 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s13 1#u32 (1) (by rfl) hinv13 h64 as ⟨v72, s14, hinv14, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v63 dropping h_v69 h_v70 h_v71 hinv13 s13 v69 v70 v71
  pat_same v63 v72 with h_v63 h_v72 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v73, s15, hinv15, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v63 h_v72 hinv14 s14 v63 v72
  store_step with CtorSpec.eo_bvurem.constant s15 hinv15 h64 as ⟨v74, s16, hinv16, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v73 dropping hinv15 s15
  store_step with Store.apply_rep s16 v74 a0 _ _ hinv16 h64 h_v74 h_a0 (by ns_tac) (by ns_tac) as ⟨v75, s17, hinv17, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v73 dropping h_v74 hinv16 s16 v74
  step as ⟨e_v76, he_v76⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s17 e_v76 (by rw [he_v76]; rfl) h_a2 hinv17 h64 as ⟨v76, s18, hinv18, h_v76⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v73 h_v75 dropping h_a2 he_v76 hinv17 e_v76 s17
  store_step with Store.apply_rep s18 v76 a1 _ _ hinv18 h64 h_v76 h_a1 (by ns_tac) (by ns_tac) as ⟨v77, s19, hinv19, h_v77⟩ growing hG carrying h_a0 h_a3 h_a4 h_v73 h_v75 dropping h_a1 h_v76 hinv18 s18 v76
  store_step with Store.apply_rep s19 v75 v77 _ _ hinv19 h64 h_v75 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s20, hinv20, h_v78⟩ growing hG carrying h_a0 h_a3 h_a4 h_v73 dropping h_v75 h_v77 hinv19 s19 v75 v77
  store_step with Store.apply_rep s20 v73 v78 _ _ hinv20 h64 h_v73 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s21, hinv21, h_v79⟩ growing hG carrying h_a0 h_a3 h_a4 dropping h_v73 h_v78 hinv20 s20 v73 v78
  store_step with CtorSpec.eo_concat.constant s21 hinv21 h64 as ⟨v80, s22, hinv22, h_v80⟩ growing hG carrying h_a0 h_a3 h_a4 h_v79 dropping hinv21 s21
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s22 e_v81 (by rw [he_v81]; rfl) h_a3 hinv22 h64 as ⟨v81, s23, hinv23, h_v81⟩ growing hG carrying h_a0 h_a4 h_v79 h_v80 dropping h_a3 he_v81 hinv22 e_v81 s22
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 0#u32 (0) (by rfl) hinv23 h64 as ⟨v82, s24, hinv24, h_v82⟩ growing hG carrying h_a0 h_a4 h_v79 h_v80 h_v81 dropping hinv23 s23
  store_step with Store.apply_rep s24 v81 v82 _ _ hinv24 h64 h_v81 h_v82 (by ns_tac) (by ns_tac) as ⟨v83, s25, hinv25, h_v83⟩ growing hG carrying h_a0 h_a4 h_v79 h_v80 dropping h_v81 h_v82 hinv24 s24 v81 v82
  store_step with Store.apply_rep s25 v80 v83 _ _ hinv25 h64 h_v80 h_v83 (by ns_tac) (by ns_tac) as ⟨v84, s26, hinv26, h_v84⟩ growing hG carrying h_a0 h_a4 h_v79 dropping h_v80 h_v83 hinv25 s25 v80 v83
  store_step with CtorSpec.eo_concat.constant s26 hinv26 h64 as ⟨v85, s27, hinv27, h_v85⟩ growing hG carrying h_a0 h_a4 h_v79 h_v84 dropping hinv26 s26
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v86, s28, hinv28, h_v86⟩ growing hG carrying h_a0 h_a4 h_v79 h_v84 h_v85 dropping hinv27 s27
  step as ⟨e_v87, he_v87⟩
  store_step with CtorSpec.eo_extract.construct s28 e_v87 (by rw [he_v87]; rfl) h_a4 h_v86 hinv28 h64 as ⟨v87, s29, hinv29, h_v87⟩ growing hG carrying h_a0 h_v79 h_v84 h_v85 dropping h_a4 h_v86 he_v87 hinv28 e_v87 s28 v86
  store_step with Store.apply_rep s29 v87 a0 _ _ hinv29 h64 h_v87 h_a0 (by ns_tac) (by ns_tac) as ⟨v88, s30, hinv30, h_v88⟩ growing hG carrying h_v79 h_v84 h_v85 dropping h_a0 h_v87 hinv29 s29 v87
  store_step with Store.apply_rep s30 v85 v88 _ _ hinv30 h64 h_v85 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s31, hinv31, h_v89⟩ growing hG carrying h_v79 h_v84 dropping h_v85 h_v88 hinv30 s30 v85 v88
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s31 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv31 h64 as ⟨v90, s32, hinv32, h_v90⟩ growing hG carrying h_v79 h_v84 h_v89 dropping hinv31 s31
  store_step with Store.apply_rep s32 v89 v90 _ _ hinv32 h64 h_v89 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s33, hinv33, h_v91⟩ growing hG carrying h_v79 h_v84 dropping h_v89 h_v90 hinv32 s32 v89 v90
  store_step with Store.apply_rep s33 v84 v91 _ _ hinv33 h64 h_v84 h_v91 (by ns_tac) (by ns_tac) as ⟨v92, s34, hinv34, h_v92⟩ growing hG carrying h_v79 dropping h_v84 h_v91 hinv33 s33 v84 v91
  store_step with Store.apply_rep s34 v79 v92 _ _ hinv34 h64 h_v79 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s35, hinv35, h_v93⟩ growing hG carrying dropping h_v79 h_v92 hinv34 s34 v79 v92
  case_done hinv35 hG with h_v93 in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v35 hn_v36 hn_v38 hn_v39 hn_v42 hn_v43 hn_v45 hn_v46 hn_v49 hn_v50 hn_v55 hn_v56 hn_v58 hn_v59 hn_v62 hn_v63 hn_v65 hn_v66 hn_v69 hn_v70

/-- Case 0 of `$eo_prog_bv-urem-pow2-not-one`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 = case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_urem_pow2_not_one` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) :
    __eo_prog_bv_urem_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_urem_pow2_not_one.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_urem_pow2_not_one
  unfold EoCases.__eo_prog_bv_urem_pow2_not_one.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) :
    body_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s a0 a1 a2 a3 a4 a5 a6 a7 a8 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_urem_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8)]
  unfold body_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_urem_pow2_not_one.case_0

theorem eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8
  unfold eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s1 a0 a1 a2 a3 a4 a5 a6 a7 a8) (fun s' t => Represents.rep s' t (__eo_prog_bv_urem_pow2_not_one x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2durem_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2durem_2dself s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_urem_self.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_urem_self.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2durem_2dself
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_urem_self.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_urem_self.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_urem_self.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_urem_self.case_0
  pat_same v7 a1 with h_v7 h_a1 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_urem_self.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_urem_self.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_urem_self.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_urem_self.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvurem.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_v13 dropping hinv3 s3
  store_step with Store.apply_rep s4 v14 a0 _ _ hinv4 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_v13 dropping h_v14 hinv4 s4 v14
  store_step with Store.apply_rep s5 v15 a0 _ _ hinv5 h64 h_v15 h_a0 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a1 h_v13 dropping h_a0 h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v13 v16 _ _ hinv6 h64 h_v13 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a1 dropping h_v13 h_v16 hinv6 s6 v13 v16
  step as ⟨e_v18, he_v18⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s7 e_v18 (by rw [he_v18]; rfl) h_a1 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_v17 dropping h_a1 he_v18 hinv7 e_v18 s7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_v17 h_v18 dropping hinv8 s8
  store_step with Store.apply_rep s9 v18 v19 _ _ hinv9 h64 h_v18 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v17 dropping h_v18 h_v19 hinv9 s9 v18 v19
  store_step with Store.apply_rep s10 v17 v20 _ _ hinv10 h64 h_v17 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying dropping h_v17 h_v20 hinv10 s10 v17 v20
  case_done hinv11 hG with h_v21 in EoCases.__eo_prog_bv_urem_self.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_bv-urem-self`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2durem_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2durem_2dself s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_urem_self.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_urem_self.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2durem_2dself s a0 a1 a2 = case_0_eo__24eo_5fprog_5fbv_2durem_2dself s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2durem_2dself case_0_eo__24eo_5fprog_5fbv_2durem_2dself
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2durem_2dself_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_bv_urem_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2durem_2dself.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_urem_self x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_urem_self.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_urem_self
  unfold EoCases.__eo_prog_bv_urem_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2durem_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2durem_2dself s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_urem_self x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2durem_2dself.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2durem_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2durem_2dself_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_urem_self.case_0

theorem eo__24eo_5fprog_5fbv_2durem_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2durem_2dself.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2durem_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2durem_2dself s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_urem_self x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2durem_2dself_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_usubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_usubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_usubo_eliminate.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvusubo.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping hinv3 s3
  store_step with Store.apply_rep s4 v14 a0 _ _ hinv4 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v14 hinv4 s4 v14
  store_step with Store.apply_rep s5 v15 a1 _ _ hinv5 h64 h_v15 h_a1 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping h_v15 hinv5 s5 v15
  store_step with Store.apply_rep s6 v13 v16 _ _ hinv6 h64 h_v13 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v13 h_v16 hinv6 s6 v13 v16
  store_step with CtorSpec.eo__3d.constant s7 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv7 s7
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo_extract.construct s8 e_v19 (by rw [he_v19]; rfl) h_a2 h_a2 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 dropping h_a2 he_v19 hinv8 e_v19 s8
  store_step with CtorSpec.eo_bvsub.constant s9 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 dropping hinv9 s9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 1#u32 (1) (by rfl) hinv10 h64 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 dropping hinv10 s10
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s11 e_v22 (by rw [he_v22]; rfl) h_v21 hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_v17 h_v18 h_v19 h_v20 dropping h_v21 he_v22 hinv11 e_v22 s11 v21
  store_step with Store.apply_rep s12 v22 a0 _ _ hinv12 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a1 h_v17 h_v18 h_v19 h_v20 dropping h_a0 h_v22 hinv12 s12 v22
  store_step with Store.apply_rep s13 v20 v23 _ _ hinv13 h64 h_v20 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a1 h_v17 h_v18 h_v19 dropping h_v20 h_v23 hinv13 s13 v20 v23
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 1#u32 (1) (by rfl) hinv14 h64 as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a1 h_v17 h_v18 h_v19 h_v24 dropping hinv14 s14
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s15 e_v26 (by rw [he_v26]; rfl) h_v25 hinv15 h64 as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a1 h_v17 h_v18 h_v19 h_v24 dropping h_v25 he_v26 hinv15 e_v26 s15 v25
  store_step with Store.apply_rep s16 v26 a1 _ _ hinv16 h64 h_v26 h_a1 (by ns_tac) (by ns_tac) as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v17 h_v18 h_v19 h_v24 dropping h_a1 h_v26 hinv16 s16 v26
  store_step with Store.apply_rep s17 v24 v27 _ _ hinv17 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v17 h_v18 h_v19 dropping h_v24 h_v27 hinv17 s17 v24 v27
  store_step with Store.apply_rep s18 v19 v28 _ _ hinv18 h64 h_v19 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v17 h_v18 dropping h_v19 h_v28 hinv18 s18 v19 v28
  store_step with Store.apply_rep s19 v18 v29 _ _ hinv19 h64 h_v18 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_v17 dropping h_v18 h_v29 hinv19 s19 v18 v29
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s20 1#u32 (1) (by rfl) hinv20 h64 as ⟨v31, s21, hinv21, h_v31⟩ growing hG carrying h_v17 h_v30 dropping hinv20 s20
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s21 e_v32 (by rw [he_v32]; rfl) h_v31 hinv21 h64 as ⟨v32, s22, hinv22, h_v32⟩ growing hG carrying h_v17 h_v30 dropping h_v31 he_v32 hinv21 e_v32 s21 v31
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s22 1#u32 (1) (by rfl) hinv22 h64 as ⟨v33, s23, hinv23, h_v33⟩ growing hG carrying h_v17 h_v30 h_v32 dropping hinv22 s22
  store_step with Store.apply_rep s23 v32 v33 _ _ hinv23 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s24, hinv24, h_v34⟩ growing hG carrying h_v17 h_v30 dropping h_v32 h_v33 hinv23 s23 v32 v33
  store_step with Store.apply_rep s24 v30 v34 _ _ hinv24 h64 h_v30 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s25, hinv25, h_v35⟩ growing hG carrying h_v17 dropping h_v30 h_v34 hinv24 s24 v30 v34
  store_step with Store.apply_rep s25 v17 v35 _ _ hinv25 h64 h_v17 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s26, hinv26, h_v36⟩ growing hG carrying dropping h_v17 h_v35 hinv25 s25 v17 v35
  case_done hinv26 hG with h_v36 in EoCases.__eo_prog_bv_usubo_eliminate.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_bv-usubo-eliminate`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_usubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_usubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_bv_usubo_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dusubo_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_usubo_eliminate x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_usubo_eliminate.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_usubo_eliminate
  unfold EoCases.__eo_prog_bv_usubo_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_usubo_eliminate x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dusubo_2deliminate.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dusubo_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_bv_usubo_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dusubo_2deliminate.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dusubo_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dusubo_2deliminate s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_usubo_eliminate x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dusubo_2deliminate_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxnor_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxnor_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xnor_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xnor_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxnor_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvxnor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with CtorSpec.eo_bvnot.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_bvxor.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 dropping h_v6 hinv7 s7 v6
  store_step with CtorSpec.eo_bvxor.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v5 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v4 h_v5 h_v7 dropping h_a1 h_v8 hinv9 s9 v8
  store_step with CtorSpec.eo_bvxor.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_v4 h_v5 h_v7 h_v9 dropping hinv10 s10
  store_step with ih.eo__24eo_5ftypeof s11 a0 _ hinv11 h64 (hG.rem hrem) h_a0 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v4 h_v5 h_v7 h_v9 h_v10 dropping h_a0 hinv11 s11
  store_step with ih.eo__24eo_5fnil s12 v10 v11 _ _ hinv12 h64 (hG.rem hrem) h_v10 h_v11 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v4 h_v5 h_v7 h_v9 dropping h_v10 h_v11 hinv12 s12 v10 v11
  store_step with Store.apply_mk_rep s13 v9 v12 _ _ hinv13 h64 h_v9 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v4 h_v5 h_v7 dropping h_v12 h_v9 hinv13 s13 v12 v9
  store_step with Store.apply_mk_rep s14 v7 v13 _ _ hinv14 h64 h_v7 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_v4 h_v5 dropping h_v13 h_v7 hinv14 s14 v13 v7
  store_step with Store.apply_mk_rep s15 v5 v14 _ _ hinv15 h64 h_v5 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_v4 dropping h_v14 h_v5 hinv15 s15 v14 v5
  store_step with Store.apply_mk_rep s16 v4 v15 _ _ hinv16 h64 h_v4 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying dropping h_v15 h_v4 hinv16 s16 v15 v4
  case_done hinv17 hG with h_v16 in EoCases.__eo_prog_bv_xnor_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_xnor_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxnor_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_xnor_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xnor_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xnor_eliminate
  unfold EoCases.__eo_prog_bv_xnor_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxnor_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dxnor_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xnor_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxnor_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dxnor_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxnor_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_xnor_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dxnor_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxnor_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dxnor_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxnor_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_xnor_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxnor_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
