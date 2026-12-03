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

set_option maxHeartbeats 25000000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _) (x_a15 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (h_a11 : Represents.rep s a11 x_a11) (h_a12 : Represents.rep s a12 x_a12) (h_a13 : Represents.rep s a13 x_a13) (h_a14 : Represents.rep s a14 x_a14) (h_a15 : Represents.rep s a15 x_a15) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) (hn_a8 : x_a8 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__3d.construct s e_v8 (by rw [he_v8]; exact empty_args) hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v6 h_v7 dropping h_a9 h_v1 h_v3 he_v8 e_v8 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__3e.construct s1 e_v15 (by rw [he_v15]; exact empty_args) hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 he_v15 hinv1 e_v15 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__2b.construct s2 e_v22 (by rw [he_v22]; exact empty_args) hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 h_v18 h_v20 h_v21 dropping h_v13 h_v14 h_v15 h_v17 he_v22 hinv2 e_v22 s2 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v21 a3 with h_v21 h_a3 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v18 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v29, he_v29⟩
  store_step with CtorSpec.eo__2b.construct s3 e_v29 (by rw [he_v29]; exact empty_args) hinv3 h64 as ⟨v29, s4, hinv4, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 h_v25 h_v27 h_v28 dropping h_v18 h_v20 h_v21 h_v22 h_v24 he_v29 hinv3 e_v29 s3 v18 v20 v21 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__40bvsize.construct s4 e_v33 (by rw [he_v33]; exact empty_args) hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 h_v25 h_v31 h_v32 dropping h_v27 h_v28 h_v29 he_v33 hinv4 e_v33 s4 v27 v28 v29
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v32 a4 with h_v32 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by scalar_tac) hinv5 h64 as ⟨v34, s6, hinv6, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 h_v25 dropping h_v31 h_v32 h_v33 hinv5 s5 v31 v32 v33
  pat_same v25 v34 with h_v25 h_v34 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 64#u32 (64) (by scalar_tac) hinv6 h64 as ⟨v35, s7, hinv7, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 h_v11 dropping h_v25 h_v34 hinv6 s6 v25 v34
  pat_same v11 v35 with h_v11 h_v35 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v36, s8, hinv8, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_v4 dropping h_v11 h_v35 hinv7 s7 v11 v35
  pat_same v4 v36 with h_v4 h_v36 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a10 as ⟨v38, x_v38, h_v38⟩ else hinv8 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v38 as ⟨v40, v41, x_v40, x_v41, h_v40, h_v41, hn_v40, hn_v41⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v40 as ⟨v43, v44, x_v43, x_v44, h_v43, h_v44, hn_v43, hn_v44⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v45, he_v45⟩
  store_step with CtorSpec.eo__3d.construct s8 e_v45 (by rw [he_v45]; exact empty_args) hinv8 h64 as ⟨v45, s9, hinv9, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a11 h_a12 h_a13 h_a14 h_a15 h_v41 h_v43 h_v44 dropping h_a10 h_v36 h_v38 h_v4 h_v40 he_v45 hinv8 e_v45 s8 v36 v38 v4 v40
  pat_same v43 v45 with h_v43 h_v45 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v44 as ⟨v47, v48, x_v47, x_v48, h_v47, h_v48, hn_v47, hn_v48⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v47 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v52, he_v52⟩
  store_step with CtorSpec.eo__3e_3d.construct s9 e_v52 (by rw [he_v52]; exact empty_args) hinv9 h64 as ⟨v52, s10, hinv10, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a11 h_a12 h_a13 h_a14 h_a15 h_v41 h_v48 h_v50 h_v51 dropping h_v43 h_v44 h_v45 h_v47 he_v52 hinv9 e_v52 s9 v43 v44 v45 v47
  pat_same v50 v52 with h_v50 h_v52 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v51 a2 with h_v51 h_a2 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by scalar_tac) hinv10 h64 as ⟨v53, s11, hinv11, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a11 h_a12 h_a13 h_a14 h_a15 h_v41 h_v48 dropping h_v50 h_v51 h_v52 hinv10 s10 v50 v51 v52
  pat_same v48 v53 with h_v48 h_v53 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s11 true hinv11 h64 as ⟨v54, s12, hinv12, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a11 h_a12 h_a13 h_a14 h_a15 h_v41 dropping h_v48 h_v53 hinv11 s11 v48 v53
  pat_same v41 v54 with h_v41 h_v54 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a11 as ⟨v56, x_v56, h_v56⟩ else hinv12 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v56 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v58 as ⟨v61, v62, x_v61, x_v62, h_v61, h_v62, hn_v61, hn_v62⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v63, he_v63⟩
  store_step with CtorSpec.eo__3d.construct s12 e_v63 (by rw [he_v63]; exact empty_args) hinv12 h64 as ⟨v63, s13, hinv13, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a12 h_a13 h_a14 h_a15 h_v59 h_v61 h_v62 dropping h_a11 h_v41 h_v54 h_v56 h_v58 he_v63 hinv12 e_v63 s12 v41 v54 v56 v58
  pat_same v61 v63 with h_v61 h_v63 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v65 as ⟨v68, v69, x_v68, x_v69, h_v68, h_v69, hn_v68, hn_v69⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v70, he_v70⟩
  store_step with CtorSpec.eo__3c.construct s13 e_v70 (by rw [he_v70]; exact empty_args) hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a12 h_a13 h_a14 h_a15 h_v59 h_v66 h_v68 h_v69 dropping h_v61 h_v62 h_v63 h_v65 he_v70 hinv13 e_v70 s13 v61 v62 v63 v65
  pat_same v68 v70 with h_v68 h_v70 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v69 a2 with h_v69 h_a2 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v66 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v74, he_v74⟩
  store_step with CtorSpec.eo_int_2epow2.construct s14 e_v74 (by rw [he_v74]; exact empty_args) hinv14 h64 as ⟨v74, s15, hinv15, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a12 h_a13 h_a14 h_a15 h_v59 h_v72 h_v73 dropping h_v66 h_v68 h_v69 h_v70 he_v74 hinv14 e_v74 s14 v66 v68 v69 v70
  pat_same v72 v74 with h_v72 h_v74 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v73 a3 with h_v73 h_a3 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v75, s16, hinv16, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a12 h_a13 h_a14 h_a15 h_v59 dropping h_v72 h_v73 h_v74 hinv15 s15 v72 v73 v74
  pat_same v59 v75 with h_v59 h_v75 using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a12 as ⟨v77, x_v77, h_v77⟩ else hinv16 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v77 as ⟨v79, v80, x_v79, x_v80, h_v79, h_v80, hn_v79, hn_v80⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v79 as ⟨v82, v83, x_v82, x_v83, h_v82, h_v83, hn_v82, hn_v83⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v84, he_v84⟩
  store_step with CtorSpec.eo__3d.construct s16 e_v84 (by rw [he_v84]; exact empty_args) hinv16 h64 as ⟨v84, s17, hinv17, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a13 h_a14 h_a15 h_v80 h_v82 h_v83 dropping h_a12 h_v59 h_v75 h_v77 h_v79 he_v84 hinv16 e_v84 s16 v59 v75 v77 v79
  pat_same v82 v84 with h_v82 h_v84 using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v83 as ⟨v86, v87, x_v86, x_v87, h_v86, h_v87, hn_v86, hn_v87⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v86 as ⟨v89, v90, x_v89, x_v90, h_v89, h_v90, hn_v89, hn_v90⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v91, he_v91⟩
  store_step with CtorSpec.eo__3e_3d.construct s17 e_v91 (by rw [he_v91]; exact empty_args) hinv17 h64 as ⟨v91, s18, hinv18, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a13 h_a14 h_a15 h_v80 h_v87 h_v89 h_v90 dropping h_v82 h_v83 h_v84 h_v86 he_v91 hinv17 e_v91 s17 v82 v83 v84 v86
  pat_same v89 v91 with h_v89 h_v91 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v90 a5 with h_v90 h_a5 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by scalar_tac) hinv18 h64 as ⟨v92, s19, hinv19, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a13 h_a14 h_a15 h_v80 h_v87 dropping h_v89 h_v90 h_v91 hinv18 s18 v89 v90 v91
  pat_same v87 v92 with h_v87 h_v92 using hinv19 else hinv19 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s19 true hinv19 h64 as ⟨v93, s20, hinv20, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a13 h_a14 h_a15 h_v80 dropping h_v87 h_v92 hinv19 s19 v87 v92
  pat_same v80 v93 with h_v80 h_v93 using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a13 as ⟨v95, x_v95, h_v95⟩ else hinv20 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v95 as ⟨v97, v98, x_v97, x_v98, h_v97, h_v98, hn_v97, hn_v98⟩ using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v97 as ⟨v100, v101, x_v100, x_v101, h_v100, h_v101, hn_v100, hn_v101⟩ using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v102, he_v102⟩
  store_step with CtorSpec.eo__3d.construct s20 e_v102 (by rw [he_v102]; exact empty_args) hinv20 h64 as ⟨v102, s21, hinv21, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a14 h_a15 h_v98 h_v100 h_v101 dropping h_a13 h_v80 h_v93 h_v95 h_v97 he_v102 hinv20 e_v102 s20 v80 v93 v95 v97
  pat_same v100 v102 with h_v100 h_v102 using hinv21 else hinv21 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v101 as ⟨v104, v105, x_v104, x_v105, h_v104, h_v105, hn_v104, hn_v105⟩ using hinv21 else hinv21 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v104 as ⟨v107, v108, x_v107, x_v108, h_v107, h_v108, hn_v107, hn_v108⟩ using hinv21 else hinv21 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v109, he_v109⟩
  store_step with CtorSpec.eo__3c.construct s21 e_v109 (by rw [he_v109]; exact empty_args) hinv21 h64 as ⟨v109, s22, hinv22, h_v109⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a14 h_a15 h_v98 h_v105 h_v107 h_v108 dropping h_v100 h_v101 h_v102 h_v104 he_v109 hinv21 e_v109 s21 v100 v101 v102 v104
  pat_same v107 v109 with h_v107 h_v109 using hinv22 else hinv22 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v108 a5 with h_v108 h_a5 using hinv22 else hinv22 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v105 as ⟨v111, v112, x_v111, x_v112, h_v111, h_v112, hn_v111, hn_v112⟩ using hinv22 else hinv22 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v113, he_v113⟩
  store_step with CtorSpec.eo_int_2epow2.construct s22 e_v113 (by rw [he_v113]; exact empty_args) hinv22 h64 as ⟨v113, s23, hinv23, h_v113⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a14 h_a15 h_v98 h_v111 h_v112 dropping h_v105 h_v107 h_v108 h_v109 he_v113 hinv22 e_v113 s22 v105 v107 v108 v109
  pat_same v111 v113 with h_v111 h_v113 using hinv23 else hinv23 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v112 a6 with h_v112 h_a6 using hinv23 else hinv23 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s23 true hinv23 h64 as ⟨v114, s24, hinv24, h_v114⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a14 h_a15 h_v98 dropping h_v111 h_v112 h_v113 hinv23 s23 v111 v112 v113
  pat_same v98 v114 with h_v98 h_v114 using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a14 as ⟨v116, x_v116, h_v116⟩ else hinv24 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v116 as ⟨v118, v119, x_v118, x_v119, h_v118, h_v119, hn_v118, hn_v119⟩ using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v118 as ⟨v121, v122, x_v121, x_v122, h_v121, h_v122, hn_v121, hn_v122⟩ using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v123, he_v123⟩
  store_step with CtorSpec.eo__3d.construct s24 e_v123 (by rw [he_v123]; exact empty_args) hinv24 h64 as ⟨v123, s25, hinv25, h_v123⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v121 h_v122 dropping h_a14 h_v114 h_v116 h_v118 h_v98 he_v123 hinv24 e_v123 s24 v114 v116 v118 v98
  pat_same v121 v123 with h_v121 h_v123 using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v122 as ⟨v125, v126, x_v125, x_v126, h_v125, h_v126, hn_v125, hn_v126⟩ using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v125 as ⟨v128, v129, x_v128, x_v129, h_v128, h_v129, hn_v128, hn_v129⟩ using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v130, he_v130⟩
  store_step with CtorSpec.eo__3c_3d.construct s25 e_v130 (by rw [he_v130]; exact empty_args) hinv25 h64 as ⟨v130, s26, hinv26, h_v130⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v128 h_v129 dropping h_v121 h_v122 h_v123 h_v125 he_v130 hinv25 e_v130 s25 v121 v122 v123 v125
  pat_same v128 v130 with h_v128 h_v130 using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v129 as ⟨v132, v133, x_v132, x_v133, h_v132, h_v133, hn_v132, hn_v133⟩ using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v132 as ⟨v135, v136, x_v135, x_v136, h_v135, h_v136, hn_v135, hn_v136⟩ using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v137, he_v137⟩
  store_step with CtorSpec.eo__2d.construct s26 e_v137 (by rw [he_v137]; exact empty_args) hinv26 h64 as ⟨v137, s27, hinv27, h_v137⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v135 h_v136 dropping h_v128 h_v129 h_v130 h_v132 he_v137 hinv26 e_v137 s26 v128 v129 v130 v132
  pat_same v135 v137 with h_v135 h_v137 using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v136 as ⟨v139, v140, x_v139, x_v140, h_v139, h_v140, hn_v139, hn_v140⟩ using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v139 as ⟨v142, v143, x_v142, x_v143, h_v142, h_v143, hn_v142, hn_v143⟩ using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v144, he_v144⟩
  store_step with CtorSpec.eo__2a.construct s27 e_v144 (by rw [he_v144]; exact empty_args) hinv27 h64 as ⟨v144, s28, hinv28, h_v144⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v140 h_v142 h_v143 dropping h_v135 h_v136 h_v137 h_v139 he_v144 hinv27 e_v144 s27 v135 v136 v137 v139
  pat_same v142 v144 with h_v142 h_v144 using hinv28 else hinv28 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s28 2#u32 (2) (by scalar_tac) hinv28 h64 as ⟨v145, s29, hinv29, h_v145⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v140 h_v143 dropping h_v142 h_v144 hinv28 s28 v142 v144
  pat_same v143 v145 with h_v143 h_v145 using hinv29 else hinv29 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v140 as ⟨v147, v148, x_v147, x_v148, h_v147, h_v148, hn_v147, hn_v148⟩ using hinv29 else hinv29 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v147 as ⟨v150, v151, x_v150, x_v151, h_v150, h_v151, hn_v150, hn_v151⟩ using hinv29 else hinv29 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v152, he_v152⟩
  store_step with CtorSpec.eo__2a.construct s29 e_v152 (by rw [he_v152]; exact empty_args) hinv29 h64 as ⟨v152, s30, hinv30, h_v152⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 h_v150 h_v151 dropping h_v140 h_v143 h_v145 h_v147 he_v152 hinv29 e_v152 s29 v140 v143 v145 v147
  pat_same v150 v152 with h_v150 h_v152 using hinv30 else hinv30 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v151 as ⟨v154, v155, x_v154, x_v155, h_v154, h_v155, hn_v154, hn_v155⟩ using hinv30 else hinv30 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v154 as ⟨v157, v158, x_v157, x_v158, h_v157, h_v158, hn_v157, hn_v158⟩ using hinv30 else hinv30 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v159, he_v159⟩
  store_step with CtorSpec.eo__2b.construct s30 e_v159 (by rw [he_v159]; exact empty_args) hinv30 h64 as ⟨v159, s31, hinv31, h_v159⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 h_v155 h_v157 h_v158 dropping h_v150 h_v151 h_v152 h_v154 he_v159 hinv30 e_v159 s30 v150 v151 v152 v154
  pat_same v157 v159 with h_v157 h_v159 using hinv31 else hinv31 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v158 a3 with h_v158 h_a3 using hinv31 else hinv31 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v155 as ⟨v161, v162, x_v161, x_v162, h_v161, h_v162, hn_v161, hn_v162⟩ using hinv31 else hinv31 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v161 as ⟨v164, v165, x_v164, x_v165, h_v164, h_v165, hn_v164, hn_v165⟩ using hinv31 else hinv31 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v166, he_v166⟩
  store_step with CtorSpec.eo__2b.construct s31 e_v166 (by rw [he_v166]; exact empty_args) hinv31 h64 as ⟨v166, s32, hinv32, h_v166⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 h_v162 h_v164 h_v165 dropping h_v155 h_v157 h_v158 h_v159 h_v161 he_v166 hinv31 e_v166 s31 v155 v157 v158 v159 v161
  pat_same v164 v166 with h_v164 h_v166 using hinv32 else hinv32 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v165 as ⟨v168, v169, x_v168, x_v169, h_v168, h_v169, hn_v168, hn_v169⟩ using hinv32 else hinv32 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v170, he_v170⟩
  store_step with CtorSpec.eo__40bvsize.construct s32 e_v170 (by rw [he_v170]; exact empty_args) hinv32 h64 as ⟨v170, s33, hinv33, h_v170⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 h_v162 h_v168 h_v169 dropping h_v164 h_v165 h_v166 he_v170 hinv32 e_v170 s32 v164 v165 v166
  pat_same v168 v170 with h_v168 h_v170 using hinv33 else hinv33 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v169 a4 with h_v169 h_a4 using hinv33 else hinv33 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s33 0#u32 (0) (by scalar_tac) hinv33 h64 as ⟨v171, s34, hinv34, h_v171⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 h_v162 dropping h_v168 h_v169 h_v170 hinv33 s33 v168 v169 v170
  pat_same v162 v171 with h_v162 h_v171 using hinv34 else hinv34 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s34 1#u32 (1) (by scalar_tac) hinv34 h64 as ⟨v172, s35, hinv35, h_v172⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v133 h_v148 dropping h_v162 h_v171 hinv34 s34 v162 v171
  pat_same v148 v172 with h_v148 h_v172 using hinv35 else hinv35 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v133 as ⟨v174, v175, x_v174, x_v175, h_v174, h_v175, hn_v174, hn_v175⟩ using hinv35 else hinv35 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v174 as ⟨v177, v178, x_v177, x_v178, h_v177, h_v178, hn_v177, hn_v178⟩ using hinv35 else hinv35 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v179, he_v179⟩
  store_step with CtorSpec.eo__2b.construct s35 e_v179 (by rw [he_v179]; exact empty_args) hinv35 h64 as ⟨v179, s36, hinv36, h_v179⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v177 h_v178 dropping h_v133 h_v148 h_v172 h_v174 he_v179 hinv35 e_v179 s35 v133 v148 v172 v174
  pat_same v177 v179 with h_v177 h_v179 using hinv36 else hinv36 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v178 as ⟨v181, v182, x_v181, x_v182, h_v181, h_v182, hn_v181, hn_v182⟩ using hinv36 else hinv36 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v181 as ⟨v184, v185, x_v184, x_v185, h_v184, h_v185, hn_v184, hn_v185⟩ using hinv36 else hinv36 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v184 as ⟨v187, v188, x_v187, x_v188, h_v187, h_v188, hn_v187, hn_v188⟩ using hinv36 else hinv36 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v189, he_v189⟩
  store_step with CtorSpec.eo_ite.construct s36 e_v189 (by rw [he_v189]; exact empty_args) hinv36 h64 as ⟨v189, s37, hinv37, h_v189⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v182 h_v185 h_v187 h_v188 dropping h_v177 h_v178 h_v179 h_v181 h_v184 he_v189 hinv36 e_v189 s36 v177 v178 v179 v181 v184
  pat_same v187 v189 with h_v187 h_v189 using hinv37 else hinv37 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v188 as ⟨v191, v192, x_v191, x_v192, h_v191, h_v192, hn_v191, hn_v192⟩ using hinv37 else hinv37 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v191 as ⟨v194, v195, x_v194, x_v195, h_v194, h_v195, hn_v194, hn_v195⟩ using hinv37 else hinv37 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v196, he_v196⟩
  store_step with CtorSpec.eo__3d.construct s37 e_v196 (by rw [he_v196]; exact empty_args) hinv37 h64 as ⟨v196, s38, hinv38, h_v196⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v182 h_v185 h_v192 h_v194 h_v195 dropping h_v187 h_v188 h_v189 h_v191 he_v196 hinv37 e_v196 s37 v187 v188 v189 v191
  pat_same v194 v196 with h_v194 h_v196 using hinv38 else hinv38 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v195 a2 with h_v195 h_a2 using hinv38 else hinv38 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s38 0#u32 (0) (by scalar_tac) hinv38 h64 as ⟨v197, s39, hinv39, h_v197⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v182 h_v185 h_v192 dropping h_v194 h_v195 h_v196 hinv38 s38 v194 v195 v196
  pat_same v192 v197 with h_v192 h_v197 using hinv39 else hinv39 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v185 a3 with h_v185 h_a3 using hinv39 else hinv39 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v182 as ⟨v199, v200, x_v199, x_v200, h_v199, h_v200, hn_v199, hn_v200⟩ using hinv39 else hinv39 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v199 as ⟨v202, v203, x_v202, x_v203, h_v202, h_v203, hn_v202, hn_v203⟩ using hinv39 else hinv39 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v204, he_v204⟩
  store_step with CtorSpec.eo__2d.construct s39 e_v204 (by rw [he_v204]; exact empty_args) hinv39 h64 as ⟨v204, s40, hinv40, h_v204⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v200 h_v202 h_v203 dropping h_v182 h_v185 h_v192 h_v197 h_v199 he_v204 hinv39 e_v204 s39 v182 v185 v192 v197 v199
  pat_same v202 v204 with h_v202 h_v204 using hinv40 else hinv40 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v203 a3 with h_v203 h_a3 using hinv40 else hinv40 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v200 as ⟨v206, v207, x_v206, x_v207, h_v206, h_v207, hn_v206, hn_v207⟩ using hinv40 else hinv40 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v206 as ⟨v209, v210, x_v209, x_v210, h_v209, h_v210, hn_v209, hn_v210⟩ using hinv40 else hinv40 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v211, he_v211⟩
  store_step with CtorSpec.eo__2b.construct s40 e_v211 (by rw [he_v211]; exact empty_args) hinv40 h64 as ⟨v211, s41, hinv41, h_v211⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v207 h_v209 h_v210 dropping h_v200 h_v202 h_v203 h_v204 h_v206 he_v211 hinv40 e_v211 s40 v200 v202 v203 v204 v206
  pat_same v209 v211 with h_v209 h_v211 using hinv41 else hinv41 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s41 1#u32 (1) (by scalar_tac) hinv41 h64 as ⟨v212, s42, hinv42, h_v212⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v207 h_v210 dropping h_v209 h_v211 hinv41 s41 v209 v211
  pat_same v210 v212 with h_v210 h_v212 using hinv42 else hinv42 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v207 as ⟨v214, v215, x_v214, x_v215, h_v214, h_v215, hn_v214, hn_v215⟩ using hinv42 else hinv42 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v214 as ⟨v217, v218, x_v217, x_v218, h_v217, h_v218, hn_v217, hn_v218⟩ using hinv42 else hinv42 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v219, he_v219⟩
  store_step with CtorSpec.eo__2b.construct s42 e_v219 (by rw [he_v219]; exact empty_args) hinv42 h64 as ⟨v219, s43, hinv43, h_v219⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v215 h_v217 h_v218 dropping h_v207 h_v210 h_v212 h_v214 he_v219 hinv42 e_v219 s42 v207 v210 v212 v214
  pat_same v217 v219 with h_v217 h_v219 using hinv43 else hinv43 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v218 as ⟨v221, v222, x_v221, x_v222, h_v221, h_v222, hn_v221, hn_v222⟩ using hinv43 else hinv43 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v223, he_v223⟩
  store_step with CtorSpec.eo_int_2elog2.construct s43 e_v223 (by rw [he_v223]; exact empty_args) hinv43 h64 as ⟨v223, s44, hinv44, h_v223⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v215 h_v221 h_v222 dropping h_v217 h_v218 h_v219 he_v223 hinv43 e_v223 s43 v217 v218 v219
  pat_same v221 v223 with h_v221 h_v223 using hinv44 else hinv44 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v222 a2 with h_v222 h_a2 using hinv44 else hinv44 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s44 0#u32 (0) (by scalar_tac) hinv44 h64 as ⟨v224, s45, hinv45, h_v224⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v175 h_v215 dropping h_v221 h_v222 h_v223 hinv44 s44 v221 v222 v223
  pat_same v215 v224 with h_v215 h_v224 using hinv45 else hinv45 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v175 as ⟨v226, v227, x_v226, x_v227, h_v226, h_v227, hn_v226, hn_v227⟩ using hinv45 else hinv45 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v226 as ⟨v229, v230, x_v229, x_v230, h_v229, h_v230, hn_v229, hn_v230⟩ using hinv45 else hinv45 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v231, he_v231⟩
  store_step with CtorSpec.eo__2b.construct s45 e_v231 (by rw [he_v231]; exact empty_args) hinv45 h64 as ⟨v231, s46, hinv46, h_v231⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v229 h_v230 dropping h_v175 h_v215 h_v224 h_v226 he_v231 hinv45 e_v231 s45 v175 v215 v224 v226
  pat_same v229 v231 with h_v229 h_v231 using hinv46 else hinv46 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v230 as ⟨v233, v234, x_v233, x_v234, h_v233, h_v234, hn_v233, hn_v234⟩ using hinv46 else hinv46 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v233 as ⟨v236, v237, x_v236, x_v237, h_v236, h_v237, hn_v236, hn_v237⟩ using hinv46 else hinv46 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v236 as ⟨v239, v240, x_v239, x_v240, h_v239, h_v240, hn_v239, hn_v240⟩ using hinv46 else hinv46 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v241, he_v241⟩
  store_step with CtorSpec.eo_ite.construct s46 e_v241 (by rw [he_v241]; exact empty_args) hinv46 h64 as ⟨v241, s47, hinv47, h_v241⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v234 h_v237 h_v239 h_v240 dropping h_v229 h_v230 h_v231 h_v233 h_v236 he_v241 hinv46 e_v241 s46 v229 v230 v231 v233 v236
  pat_same v239 v241 with h_v239 h_v241 using hinv47 else hinv47 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v240 as ⟨v243, v244, x_v243, x_v244, h_v243, h_v244, hn_v243, hn_v244⟩ using hinv47 else hinv47 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v243 as ⟨v246, v247, x_v246, x_v247, h_v246, h_v247, hn_v246, hn_v247⟩ using hinv47 else hinv47 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v248, he_v248⟩
  store_step with CtorSpec.eo__3d.construct s47 e_v248 (by rw [he_v248]; exact empty_args) hinv47 h64 as ⟨v248, s48, hinv48, h_v248⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v234 h_v237 h_v244 h_v246 h_v247 dropping h_v239 h_v240 h_v241 h_v243 he_v248 hinv47 e_v248 s47 v239 v240 v241 v243
  pat_same v246 v248 with h_v246 h_v248 using hinv48 else hinv48 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v247 a5 with h_v247 h_a5 using hinv48 else hinv48 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s48 0#u32 (0) (by scalar_tac) hinv48 h64 as ⟨v249, s49, hinv49, h_v249⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v234 h_v237 h_v244 dropping h_v246 h_v247 h_v248 hinv48 s48 v246 v247 v248
  pat_same v244 v249 with h_v244 h_v249 using hinv49 else hinv49 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v237 a6 with h_v237 h_a6 using hinv49 else hinv49 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v234 as ⟨v251, v252, x_v251, x_v252, h_v251, h_v252, hn_v251, hn_v252⟩ using hinv49 else hinv49 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v251 as ⟨v254, v255, x_v254, x_v255, h_v254, h_v255, hn_v254, hn_v255⟩ using hinv49 else hinv49 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v256, he_v256⟩
  store_step with CtorSpec.eo__2d.construct s49 e_v256 (by rw [he_v256]; exact empty_args) hinv49 h64 as ⟨v256, s50, hinv50, h_v256⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v252 h_v254 h_v255 dropping h_v234 h_v237 h_v244 h_v249 h_v251 he_v256 hinv49 e_v256 s49 v234 v237 v244 v249 v251
  pat_same v254 v256 with h_v254 h_v256 using hinv50 else hinv50 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v255 a6 with h_v255 h_a6 using hinv50 else hinv50 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v252 as ⟨v258, v259, x_v258, x_v259, h_v258, h_v259, hn_v258, hn_v259⟩ using hinv50 else hinv50 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v258 as ⟨v261, v262, x_v261, x_v262, h_v261, h_v262, hn_v261, hn_v262⟩ using hinv50 else hinv50 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v263, he_v263⟩
  store_step with CtorSpec.eo__2b.construct s50 e_v263 (by rw [he_v263]; exact empty_args) hinv50 h64 as ⟨v263, s51, hinv51, h_v263⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v259 h_v261 h_v262 dropping h_v252 h_v254 h_v255 h_v256 h_v258 he_v263 hinv50 e_v263 s50 v252 v254 v255 v256 v258
  pat_same v261 v263 with h_v261 h_v263 using hinv51 else hinv51 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s51 1#u32 (1) (by scalar_tac) hinv51 h64 as ⟨v264, s52, hinv52, h_v264⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v259 h_v262 dropping h_v261 h_v263 hinv51 s51 v261 v263
  pat_same v262 v264 with h_v262 h_v264 using hinv52 else hinv52 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v259 as ⟨v266, v267, x_v266, x_v267, h_v266, h_v267, hn_v266, hn_v267⟩ using hinv52 else hinv52 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v266 as ⟨v269, v270, x_v269, x_v270, h_v269, h_v270, hn_v269, hn_v270⟩ using hinv52 else hinv52 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v271, he_v271⟩
  store_step with CtorSpec.eo__2b.construct s52 e_v271 (by rw [he_v271]; exact empty_args) hinv52 h64 as ⟨v271, s53, hinv53, h_v271⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v267 h_v269 h_v270 dropping h_v259 h_v262 h_v264 h_v266 he_v271 hinv52 e_v271 s52 v259 v262 v264 v266
  pat_same v269 v271 with h_v269 h_v271 using hinv53 else hinv53 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v270 as ⟨v273, v274, x_v273, x_v274, h_v273, h_v274, hn_v273, hn_v274⟩ using hinv53 else hinv53 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v275, he_v275⟩
  store_step with CtorSpec.eo_int_2elog2.construct s53 e_v275 (by rw [he_v275]; exact empty_args) hinv53 h64 as ⟨v275, s54, hinv54, h_v275⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v267 h_v273 h_v274 dropping h_v269 h_v270 h_v271 he_v275 hinv53 e_v275 s53 v269 v270 v271
  pat_same v273 v275 with h_v273 h_v275 using hinv54 else hinv54 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v274 a5 with h_v274 h_a5 using hinv54 else hinv54 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s54 0#u32 (0) (by scalar_tac) hinv54 h64 as ⟨v276, s55, hinv55, h_v276⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 h_v267 dropping h_v273 h_v274 h_v275 hinv54 s54 v273 v274 v275
  pat_same v267 v276 with h_v267 h_v276 using hinv55 else hinv55 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s55 0#u32 (0) (by scalar_tac) hinv55 h64 as ⟨v277, s56, hinv56, h_v277⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 h_v126 h_v227 dropping h_v267 h_v276 hinv55 s55 v267 v276
  pat_same v227 v277 with h_v227 h_v277 using hinv56 else hinv56 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v126 a1 with h_v126 h_a1 using hinv56 else hinv56 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  store_step with Store.literal_boolean_spec s56 true hinv56 h64 as ⟨v278, s57, hinv57, h_v278⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a15 h_v119 dropping h_v126 h_v227 h_v277 hinv56 s56 v126 v227 v277
  pat_same v119 v278 with h_v119 h_v278 using hinv57 else hinv57 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a15 as ⟨v280, x_v280, h_v280⟩ else hinv57 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v280 as ⟨v282, v283, x_v282, x_v283, h_v282, h_v283, hn_v282, hn_v283⟩ using hinv57 else hinv57 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v282 as ⟨v285, v286, x_v285, x_v286, h_v285, h_v286, hn_v285, hn_v286⟩ using hinv57 else hinv57 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v287, he_v287⟩
  store_step with CtorSpec.eo__3d.construct s57 e_v287 (by rw [he_v287]; exact empty_args) hinv57 h64 as ⟨v287, s58, hinv58, h_v287⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v283 h_v285 h_v286 dropping h_a15 h_v119 h_v278 h_v280 h_v282 he_v287 hinv57 e_v287 s57 v119 v278 v280 v282
  pat_same v285 v287 with h_v285 h_v287 using hinv58 else hinv58 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v286 a8 with h_v286 h_a8 using hinv58 else hinv58 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v283 as ⟨v289, v290, x_v289, x_v290, h_v289, h_v290, hn_v289, hn_v290⟩ using hinv58 else hinv58 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v289 as ⟨v292, v293, x_v292, x_v293, h_v292, h_v293, hn_v292, hn_v293⟩ using hinv58 else hinv58 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v294, he_v294⟩
  store_step with CtorSpec.eo__2b.construct s58 e_v294 (by rw [he_v294]; exact empty_args) hinv58 h64 as ⟨v294, s59, hinv59, h_v294⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v290 h_v292 h_v293 dropping h_v283 h_v285 h_v286 h_v287 h_v289 he_v294 hinv58 e_v294 s58 v283 v285 v286 v287 v289
  pat_same v292 v294 with h_v292 h_v294 using hinv59 else hinv59 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s59 1#u32 (1) (by scalar_tac) hinv59 h64 as ⟨v295, s60, hinv60, h_v295⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v290 h_v293 dropping h_v292 h_v294 hinv59 s59 v292 v294
  pat_same v293 v295 with h_v293 h_v295 using hinv60 else hinv60 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v290 as ⟨v297, v298, x_v297, x_v298, h_v297, h_v298, hn_v297, hn_v298⟩ using hinv60 else hinv60 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v297 as ⟨v300, v301, x_v300, x_v301, h_v300, h_v301, hn_v300, hn_v301⟩ using hinv60 else hinv60 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v302, he_v302⟩
  store_step with CtorSpec.eo__2b.construct s60 e_v302 (by rw [he_v302]; exact empty_args) hinv60 h64 as ⟨v302, s61, hinv61, h_v302⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v298 h_v300 h_v301 dropping h_v290 h_v293 h_v295 h_v297 he_v302 hinv60 e_v302 s60 v290 v293 v295 v297
  pat_same v300 v302 with h_v300 h_v302 using hinv61 else hinv61 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v301 as ⟨v304, v305, x_v304, x_v305, h_v304, h_v305, hn_v304, hn_v305⟩ using hinv61 else hinv61 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_unapply h_v304 as ⟨v307, v308, x_v307, x_v308, h_v307, h_v308, hn_v307, hn_v308⟩ using hinv61 else hinv61 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v309, he_v309⟩
  store_step with CtorSpec.eo__2d.construct s61 e_v309 (by rw [he_v309]; exact empty_args) hinv61 h64 as ⟨v309, s62, hinv62, h_v309⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v298 h_v305 h_v307 h_v308 dropping h_v300 h_v301 h_v302 h_v304 he_v309 hinv61 e_v309 s61 v300 v301 v302 v304
  pat_same v307 v309 with h_v307 h_v309 using hinv62 else hinv62 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v308 a0 with h_v308 h_a0 using hinv62 else hinv62 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  pat_same v305 a1 with h_v305 h_a1 using hinv62 else hinv62 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s62 0#u32 (0) (by scalar_tac) hinv62 h64 as ⟨v310, s63, hinv63, h_v310⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v298 dropping h_v305 h_v307 h_v308 h_v309 hinv62 s62 v305 v307 v308 v309
  pat_same v298 v310 with h_v298 h_v310 using hinv63 else hinv63 hG in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  step as ⟨e_v311, he_v311⟩
  store_step with CtorSpec.eo__3d.construct s63 e_v311 (by rw [he_v311]; exact empty_args) hinv63 h64 as ⟨v311, s64, hinv64, h_v311⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 dropping h_v298 h_v310 he_v311 hinv63 e_v311 s63 v298 v310
  step as ⟨e_v312, he_v312⟩
  store_step with CtorSpec.eo_extract.construct s64 e_v312 (by rw [he_v312]; rfl) h_a0 h_a1 hinv64 h64 as ⟨v312, s65, hinv65, h_v312⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 dropping h_a0 h_a1 he_v312 hinv64 e_v312 s64
  step as ⟨e_v313, he_v313⟩
  store_step with CtorSpec.eo_bvmul.construct s65 e_v313 (by rw [he_v313]; exact empty_args) hinv65 h64 as ⟨v313, s66, hinv66, h_v313⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 dropping he_v313 hinv65 e_v313 s65
  step as ⟨e_v314, he_v314⟩
  store_step with CtorSpec.eo_concat.construct s66 e_v314 (by rw [he_v314]; exact empty_args) hinv66 h64 as ⟨v314, s67, hinv67, h_v314⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 dropping he_v314 hinv66 e_v314 s66
  step as ⟨e_v315, he_v315⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s67 e_v315 (by rw [he_v315]; rfl) h_a3 hinv67 h64 as ⟨v315, s68, hinv68, h_v315⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v314 dropping he_v315 hinv67 e_v315 s67
  store_step with Store.apply_rep s68 v315 a2 _ _ hinv68 h64 h_v315 h_a2 (by ns_tac) (by ns_tac) as ⟨v316, s69, hinv69, h_v316⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v314 dropping h_v315 hinv68 s68 v315
  store_step with Store.apply_rep s69 v314 v316 _ _ hinv69 h64 h_v314 h_v316 (by ns_tac) (by ns_tac) as ⟨v317, s70, hinv70, h_v317⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 dropping h_v314 h_v316 hinv69 s69 v314 v316
  step as ⟨e_v318, he_v318⟩
  store_step with CtorSpec.eo_concat.construct s70 e_v318 (by rw [he_v318]; exact empty_args) hinv70 h64 as ⟨v318, s71, hinv71, h_v318⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v317 dropping he_v318 hinv70 e_v318 s70
  store_step with Store.apply_rep s71 v318 a4 _ _ hinv71 h64 h_v318 h_a4 (by ns_tac) (by ns_tac) as ⟨v319, s72, hinv72, h_v319⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v317 dropping h_v318 hinv71 s71 v318
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s72 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv72 h64 as ⟨v320, s73, hinv73, h_v320⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v317 h_v319 dropping hinv72 s72
  store_step with Store.apply_rep s73 v319 v320 _ _ hinv73 h64 h_v319 h_v320 (by ns_tac) (by ns_tac) as ⟨v321, s74, hinv74, h_v321⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 h_v317 dropping h_v319 h_v320 hinv73 s73 v319 v320
  store_step with Store.apply_rep s74 v317 v321 _ _ hinv74 h64 h_v317 h_v321 (by ns_tac) (by ns_tac) as ⟨v322, s75, hinv75, h_v322⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v313 dropping h_v317 h_v321 hinv74 s74 v317 v321
  store_step with Store.apply_rep s75 v313 v322 _ _ hinv75 h64 h_v313 h_v322 (by ns_tac) (by ns_tac) as ⟨v323, s76, hinv76, h_v323⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 dropping h_v313 h_v322 hinv75 s75 v313 v322
  step as ⟨e_v324, he_v324⟩
  store_step with CtorSpec.eo_bvmul.construct s76 e_v324 (by rw [he_v324]; exact empty_args) hinv76 h64 as ⟨v324, s77, hinv77, h_v324⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v323 dropping he_v324 hinv76 e_v324 s76
  step as ⟨e_v325, he_v325⟩
  store_step with CtorSpec.eo_concat.construct s77 e_v325 (by rw [he_v325]; exact empty_args) hinv77 h64 as ⟨v325, s78, hinv78, h_v325⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_v311 h_v312 h_v323 h_v324 dropping he_v325 hinv77 e_v325 s77
  step as ⟨e_v326, he_v326⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s78 e_v326 (by rw [he_v326]; rfl) h_a6 hinv78 h64 as ⟨v326, s79, hinv79, h_v326⟩ growing hG carrying h_a2 h_a3 h_a4 h_a5 h_a7 h_a8 h_v311 h_v312 h_v323 h_v324 h_v325 dropping h_a6 he_v326 hinv78 e_v326 s78
  store_step with Store.apply_rep s79 v326 a5 _ _ hinv79 h64 h_v326 h_a5 (by ns_tac) (by ns_tac) as ⟨v327, s80, hinv80, h_v327⟩ growing hG carrying h_a2 h_a3 h_a4 h_a7 h_a8 h_v311 h_v312 h_v323 h_v324 h_v325 dropping h_a5 h_v326 hinv79 s79 v326
  store_step with Store.apply_rep s80 v325 v327 _ _ hinv80 h64 h_v325 h_v327 (by ns_tac) (by ns_tac) as ⟨v328, s81, hinv81, h_v328⟩ growing hG carrying h_a2 h_a3 h_a4 h_a7 h_a8 h_v311 h_v312 h_v323 h_v324 dropping h_v325 h_v327 hinv80 s80 v325 v327
  step as ⟨e_v329, he_v329⟩
  store_step with CtorSpec.eo_concat.construct s81 e_v329 (by rw [he_v329]; exact empty_args) hinv81 h64 as ⟨v329, s82, hinv82, h_v329⟩ growing hG carrying h_a2 h_a3 h_a4 h_a7 h_a8 h_v311 h_v312 h_v323 h_v324 h_v328 dropping he_v329 hinv81 e_v329 s81
  store_step with Store.apply_rep s82 v329 a7 _ _ hinv82 h64 h_v329 h_a7 (by ns_tac) (by ns_tac) as ⟨v330, s83, hinv83, h_v330⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v324 h_v328 dropping h_a7 h_v329 hinv82 s82 v329
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s83 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv83 h64 as ⟨v331, s84, hinv84, h_v331⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v324 h_v328 h_v330 dropping hinv83 s83
  store_step with Store.apply_rep s84 v330 v331 _ _ hinv84 h64 h_v330 h_v331 (by ns_tac) (by ns_tac) as ⟨v332, s85, hinv85, h_v332⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v324 h_v328 dropping h_v330 h_v331 hinv84 s84 v330 v331
  store_step with Store.apply_rep s85 v328 v332 _ _ hinv85 h64 h_v328 h_v332 (by ns_tac) (by ns_tac) as ⟨v333, s86, hinv86, h_v333⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v324 dropping h_v328 h_v332 hinv85 s85 v328 v332
  store_step with Store.apply_rep s86 v324 v333 _ _ hinv86 h64 h_v324 h_v333 (by ns_tac) (by ns_tac) as ⟨v334, s87, hinv87, h_v334⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 dropping h_v324 h_v333 hinv86 s86 v324 v333
  step as ⟨e_v335, he_v335⟩
  store_step with CtorSpec.eo_bvmul.construct s87 e_v335 (by rw [he_v335]; exact empty_args) hinv87 h64 as ⟨v335, s88, hinv88, h_v335⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 dropping he_v335 hinv87 e_v335 s87
  step as ⟨e_v336, he_v336⟩
  store_step with CtorSpec.eo_concat.construct s88 e_v336 (by rw [he_v336]; exact empty_args) hinv88 h64 as ⟨v336, s89, hinv89, h_v336⟩ growing hG carrying h_a2 h_a3 h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 dropping he_v336 hinv88 e_v336 s88
  step as ⟨e_v337, he_v337⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s89 e_v337 (by rw [he_v337]; rfl) h_a3 hinv89 h64 as ⟨v337, s90, hinv90, h_v337⟩ growing hG carrying h_a2 h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v336 dropping h_a3 he_v337 hinv89 e_v337 s89
  store_step with Store.apply_rep s90 v337 a2 _ _ hinv90 h64 h_v337 h_a2 (by ns_tac) (by ns_tac) as ⟨v338, s91, hinv91, h_v338⟩ growing hG carrying h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v336 dropping h_a2 h_v337 hinv90 s90 v337
  store_step with Store.apply_rep s91 v336 v338 _ _ hinv91 h64 h_v336 h_v338 (by ns_tac) (by ns_tac) as ⟨v339, s92, hinv92, h_v339⟩ growing hG carrying h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 dropping h_v336 h_v338 hinv91 s91 v336 v338
  step as ⟨e_v340, he_v340⟩
  store_step with CtorSpec.eo_concat.construct s92 e_v340 (by rw [he_v340]; exact empty_args) hinv92 h64 as ⟨v340, s93, hinv93, h_v340⟩ growing hG carrying h_a4 h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v339 dropping he_v340 hinv92 e_v340 s92
  store_step with Store.apply_rep s93 v340 a4 _ _ hinv93 h64 h_v340 h_a4 (by ns_tac) (by ns_tac) as ⟨v341, s94, hinv94, h_v341⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v339 dropping h_a4 h_v340 hinv93 s93 v340
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s94 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv94 h64 as ⟨v342, s95, hinv95, h_v342⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v339 h_v341 dropping hinv94 s94
  store_step with Store.apply_rep s95 v341 v342 _ _ hinv95 h64 h_v341 h_v342 (by ns_tac) (by ns_tac) as ⟨v343, s96, hinv96, h_v343⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 h_v339 dropping h_v341 h_v342 hinv95 s95 v341 v342
  store_step with Store.apply_rep s96 v339 v343 _ _ hinv96 h64 h_v339 h_v343 (by ns_tac) (by ns_tac) as ⟨v344, s97, hinv97, h_v344⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 dropping h_v339 h_v343 hinv96 s96 v339 v343
  store_step with ih.eo__24eo_5ftypeof s97 v344 _ hinv97 h64 (hG.rem hrem) h_v344 as ⟨v345, s98, hinv98, h_v345⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 h_v335 dropping h_v344 hinv97 s97 v344
  store_step with ih.eo__24eo_5fnil s98 v335 v345 _ _ hinv98 h64 (hG.rem hrem) h_v335 h_v345 as ⟨v346, s99, hinv99, h_v346⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 h_v334 dropping h_v335 h_v345 hinv98 s98 v335 v345
  store_step with Store.apply_mk_rep s99 v334 v346 _ _ hinv99 h64 h_v334 h_v346 as ⟨v347, s100, hinv100, h_v347⟩ growing hG carrying h_a8 h_v311 h_v312 h_v323 dropping h_v334 h_v346 hinv99 s99 v334 v346
  store_step with Store.apply_mk_rep s100 v323 v347 _ _ hinv100 h64 h_v323 h_v347 as ⟨v348, s101, hinv101, h_v348⟩ growing hG carrying h_a8 h_v311 h_v312 dropping h_v323 h_v347 hinv100 s100 v323 v347
  store_step with Store.apply_mk_rep s101 v312 v348 _ _ hinv101 h64 h_v312 h_v348 as ⟨v349, s102, hinv102, h_v349⟩ growing hG carrying h_a8 h_v311 dropping h_v312 h_v348 hinv101 s101 v312 v348
  store_step with Store.apply_mk_rep s102 v311 v349 _ _ hinv102 h64 h_v311 h_v349 as ⟨v350, s103, hinv103, h_v350⟩ growing hG carrying h_a8 dropping h_v311 h_v349 hinv102 s102 v311 v349
  step as ⟨e_v351, he_v351⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s103 e_v351 (by rw [he_v351]; rfl) h_a8 hinv103 h64 as ⟨v351, s104, hinv104, h_v351⟩ growing hG carrying h_v350 dropping h_a8 he_v351 hinv103 e_v351 s103
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s104 0#u32 (0) (by scalar_tac) hinv104 h64 as ⟨v352, s105, hinv105, h_v352⟩ growing hG carrying h_v350 h_v351 dropping hinv104 s104
  store_step with Store.apply_rep s105 v351 v352 _ _ hinv105 h64 h_v351 h_v352 (by ns_tac) (by ns_tac) as ⟨v353, s106, hinv106, h_v353⟩ growing hG carrying h_v350 dropping h_v351 h_v352 hinv105 s105 v351 v352
  store_step with Store.apply_mk_rep s106 v350 v353 _ _ hinv106 h64 h_v350 h_v353 as ⟨v354, s107, hinv107, h_v354⟩ growing hG carrying dropping h_v350 h_v353 hinv106 s106 v350 v353
  case_done hinv107 hG with h_v354 in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v40 hn_v41 hn_v43 hn_v44 hn_v47 hn_v48 hn_v50 hn_v51 hn_v58 hn_v59 hn_v61 hn_v62 hn_v65 hn_v66 hn_v68 hn_v69 hn_v72 hn_v73 hn_v79 hn_v80 hn_v82 hn_v83 hn_v86 hn_v87 hn_v89 hn_v90 hn_v97 hn_v98 hn_v100 hn_v101 hn_v104 hn_v105 hn_v107 hn_v108 hn_v111 hn_v112 hn_v118 hn_v119 hn_v121 hn_v122 hn_v125 hn_v126 hn_v128 hn_v129 hn_v132 hn_v133 hn_v135 hn_v136 hn_v139 hn_v140 hn_v142 hn_v143 hn_v147 hn_v148 hn_v150 hn_v151 hn_v154 hn_v155 hn_v157 hn_v158 hn_v161 hn_v162 hn_v164 hn_v165 hn_v168 hn_v169 hn_v174 hn_v175 hn_v177 hn_v178 hn_v181 hn_v182 hn_v184 hn_v185 hn_v187 hn_v188 hn_v191 hn_v192 hn_v194 hn_v195 hn_v199 hn_v200 hn_v202 hn_v203 hn_v206 hn_v207 hn_v209 hn_v210 hn_v214 hn_v215 hn_v217 hn_v218 hn_v221 hn_v222 hn_v226 hn_v227 hn_v229 hn_v230 hn_v233 hn_v234 hn_v236 hn_v237 hn_v239 hn_v240 hn_v243 hn_v244 hn_v246 hn_v247 hn_v251 hn_v252 hn_v254 hn_v255 hn_v258 hn_v259 hn_v261 hn_v262 hn_v266 hn_v267 hn_v269 hn_v270 hn_v273 hn_v274 hn_v282 hn_v283 hn_v285 hn_v286 hn_v289 hn_v290 hn_v292 hn_v293 hn_v297 hn_v298 hn_v300 hn_v301 hn_v304 hn_v305 hn_v307 hn_v308

set_option maxHeartbeats 25000000 in
/-- logos's `__eo_prog_bv_extract_mult_leading_bit` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _) (x_a15 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) (hw_a10 : Valid.valid x_a10) (hw_a11 : Valid.valid x_a11) (hw_a12 : Valid.valid x_a12) (hw_a13 : Valid.valid x_a13) (hw_a14 : Valid.valid x_a14) (hw_a15 : Valid.valid x_a15) :
    __eo_prog_bv_extract_mult_leading_bit x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else if x_a7 = Eo.Term.Stuck then HasStuck.stuck else if x_a8 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_extract_mult_leading_bit
  unfold EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0
  logos_eq

set_option maxHeartbeats 25000000 in
theorem body_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _) (x_a15 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (h_a11 : Represents.rep s a11 x_a11) (h_a12 : Represents.rep s a12 x_a12) (h_a13 : Represents.rep s a13 x_a13) (h_a14 : Represents.rep s a14 x_a14) (h_a15 : Represents.rep s a15 x_a15) :
    body_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_extract_mult_leading_bit x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9) (by valid_tac hinv h_a10) (by valid_tac hinv h_a11) (by valid_tac hinv h_a12) (by valid_tac hinv h_a13) (by valid_tac hinv h_a14) (by valid_tac hinv h_a15)]
  unfold body_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  stuck_check h_a7 : x_a7 as hn_a7 else hinv hG
  stuck_check h_a8 : x_a8 as hn_a8 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hc0 in EoCases.__eo_prog_bv_extract_mult_leading_bit.case_0

set_option maxHeartbeats 25000000 in
theorem eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14 h_a15
  unfold eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) (fun s' t => Represents.rep s' t (__eo_prog_bv_extract_mult_leading_bit x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 x_a15 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn) (by congr_one h_a10 hn) (by congr_one h_a11 hn) (by congr_one h_a12 hn) (by congr_one h_a13 hn) (by congr_one h_a14 hn) (by congr_one h_a15 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
