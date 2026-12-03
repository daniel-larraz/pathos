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

set_option maxHeartbeats 4000000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_concat_pullup2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_concat_pullup2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__3d.construct s e_v8 (by rw [he_v8]; exact empty_args) hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v4 h_v6 h_v7 dropping h_a8 h_v1 h_v3 he_v8 e_v8 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v7 a6 with h_v7 h_a6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__2d.construct s1 e_v15 (by rw [he_v15]; exact empty_args) hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 he_v15 hinv1 e_v15 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__40bvsize.construct s2 e_v19 (by rw [he_v19]; exact empty_args) hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 he_v19 hinv2 e_v19 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v18 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo_concat.construct s3 e_v26 (by rw [he_v26]; exact empty_args) hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v11 h_v22 h_v24 h_v25 dropping h_v17 h_v18 h_v19 h_v21 he_v26 hinv3 e_v26 s3 v17 v18 v19 v21
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v25 a3 with h_v25 h_a3 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v22 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo_concat.construct s4 e_v33 (by rw [he_v33]; exact empty_args) hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v11 h_v29 h_v31 h_v32 dropping h_v22 h_v24 h_v25 h_v26 h_v28 he_v33 hinv4 e_v33 s4 v22 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v32 a2 with h_v32 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v29 a4 with h_v29 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v11 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo__40bvsize.construct s5 e_v37 (by rw [he_v37]; exact empty_args) hinv5 h64 as ⟨v37, s6, hinv6, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v35 h_v36 dropping h_v11 h_v29 h_v31 h_v32 h_v33 he_v37 hinv5 e_v37 s5 v11 v29 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v36 a3 with h_v36 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v39, x_v39, h_v39⟩ else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v39 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v46, he_v46⟩
  store_step with CtorSpec.eo__3d.construct s6 e_v46 (by rw [he_v46]; exact empty_args) hinv6 h64 as ⟨v46, s7, hinv7, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v42 h_v44 h_v45 dropping h_a9 h_v35 h_v36 h_v37 h_v39 h_v41 he_v46 hinv6 e_v46 s6 v35 v36 v37 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v45 a5 with h_v45 h_a5 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v42 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v48 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v53, he_v53⟩
  store_step with CtorSpec.eo__2d.construct s7 e_v53 (by rw [he_v53]; exact empty_args) hinv7 h64 as ⟨v53, s8, hinv8, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v49 h_v51 h_v52 dropping h_v42 h_v44 h_v45 h_v46 h_v48 he_v53 hinv7 e_v53 s7 v42 v44 v45 v46 v48
  pat_same v51 v53 with h_v51 h_v53 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo__40bvsize.construct s8 e_v57 (by rw [he_v57]; exact empty_args) hinv8 h64 as ⟨v57, s9, hinv9, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v49 h_v55 h_v56 dropping h_v51 h_v52 h_v53 he_v57 hinv8 e_v57 s8 v51 v52 v53
  pat_same v55 v57 with h_v55 h_v57 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v56 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v59 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo_concat.construct s9 e_v64 (by rw [he_v64]; exact empty_args) hinv9 h64 as ⟨v64, s10, hinv10, h_v64⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v49 h_v60 h_v62 h_v63 dropping h_v55 h_v56 h_v57 h_v59 he_v64 hinv9 e_v64 s9 v55 v56 v57 v59
  pat_same v62 v64 with h_v62 h_v64 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v63 a3 with h_v63 h_a3 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v60 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v71, he_v71⟩
  store_step with CtorSpec.eo_concat.construct s10 e_v71 (by rw [he_v71]; exact empty_args) hinv10 h64 as ⟨v71, s11, hinv11, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v49 h_v67 h_v69 h_v70 dropping h_v60 h_v62 h_v63 h_v64 h_v66 he_v71 hinv10 e_v71 s10 v60 v62 v63 v64 v66
  pat_same v69 v71 with h_v69 h_v71 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v70 a2 with h_v70 h_a2 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v67 a4 with h_v67 h_a4 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by scalar_tac) hinv11 h64 as ⟨v72, s12, hinv12, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v49 dropping h_v67 h_v69 h_v70 h_v71 hinv11 s11 v67 v69 v70 v71
  pat_same v49 v72 with h_v49 h_v72 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a10 as ⟨v74, x_v74, h_v74⟩ else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v74 as ⟨v76, v77, x_v76, x_v77, h_v76, h_v77, hn_v76, hn_v77⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v76 as ⟨v79, v80, x_v79, x_v80, h_v79, h_v80, hn_v79, hn_v80⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__3d.construct s12 e_v81 (by rw [he_v81]; exact empty_args) hinv12 h64 as ⟨v81, s13, hinv13, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v77 h_v79 h_v80 dropping h_a10 h_v49 h_v72 h_v74 h_v76 he_v81 hinv12 e_v81 s12 v49 v72 v74 v76
  pat_same v79 v81 with h_v79 h_v81 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v80 a7 with h_v80 h_a7 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v77 as ⟨v83, v84, x_v83, x_v84, h_v83, h_v84, hn_v83, hn_v84⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v83 as ⟨v86, v87, x_v86, x_v87, h_v86, h_v87, hn_v86, hn_v87⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v88, he_v88⟩
  store_step with CtorSpec.eo__2d.construct s13 e_v88 (by rw [he_v88]; exact empty_args) hinv13 h64 as ⟨v88, s14, hinv14, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v86 h_v87 dropping h_v77 h_v79 h_v80 h_v81 h_v83 he_v88 hinv13 e_v88 s13 v77 v79 v80 v81 v83
  pat_same v86 v88 with h_v86 h_v88 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v87 as ⟨v90, v91, x_v90, x_v91, h_v90, h_v91, hn_v90, hn_v91⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v90 as ⟨v93, v94, x_v93, x_v94, h_v93, h_v94, hn_v93, hn_v94⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v95, he_v95⟩
  store_step with CtorSpec.eo__2d.construct s14 e_v95 (by rw [he_v95]; exact empty_args) hinv14 h64 as ⟨v95, s15, hinv15, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v91 h_v93 h_v94 dropping h_v86 h_v87 h_v88 h_v90 he_v95 hinv14 e_v95 s14 v86 v87 v88 v90
  pat_same v93 v95 with h_v93 h_v95 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v94 as ⟨v97, v98, x_v97, x_v98, h_v97, h_v98, hn_v97, hn_v98⟩ using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v99, he_v99⟩
  store_step with CtorSpec.eo__40bvsize.construct s15 e_v99 (by rw [he_v99]; exact empty_args) hinv15 h64 as ⟨v99, s16, hinv16, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v91 h_v97 h_v98 dropping h_v93 h_v94 h_v95 he_v99 hinv15 e_v99 s15 v93 v94 v95
  pat_same v97 v99 with h_v97 h_v99 using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v98 as ⟨v101, v102, x_v101, x_v102, h_v101, h_v102, hn_v101, hn_v102⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v101 as ⟨v104, v105, x_v104, x_v105, h_v104, h_v105, hn_v104, hn_v105⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v106, he_v106⟩
  store_step with CtorSpec.eo_concat.construct s16 e_v106 (by rw [he_v106]; exact empty_args) hinv16 h64 as ⟨v106, s17, hinv17, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v91 h_v102 h_v104 h_v105 dropping h_v101 h_v97 h_v98 h_v99 he_v106 hinv16 e_v106 s16 v101 v97 v98 v99
  pat_same v104 v106 with h_v104 h_v106 using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v105 a3 with h_v105 h_a3 using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v102 as ⟨v108, v109, x_v108, x_v109, h_v108, h_v109, hn_v108, hn_v109⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v108 as ⟨v111, v112, x_v111, x_v112, h_v111, h_v112, hn_v111, hn_v112⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v113, he_v113⟩
  store_step with CtorSpec.eo_concat.construct s17 e_v113 (by rw [he_v113]; exact empty_args) hinv17 h64 as ⟨v113, s18, hinv18, h_v113⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v91 h_v109 h_v111 h_v112 dropping h_v102 h_v104 h_v105 h_v106 h_v108 he_v113 hinv17 e_v113 s17 v102 v104 v105 v106 v108
  pat_same v111 v113 with h_v111 h_v113 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v112 a2 with h_v112 h_a2 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v109 a4 with h_v109 h_a4 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_unapply h_v91 as ⟨v115, v116, x_v115, x_v116, h_v115, h_v116, hn_v115, hn_v116⟩ using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v117, he_v117⟩
  store_step with CtorSpec.eo__40bvsize.construct s18 e_v117 (by rw [he_v117]; exact empty_args) hinv18 h64 as ⟨v117, s19, hinv19, h_v117⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v115 h_v116 dropping h_v109 h_v111 h_v112 h_v113 h_v91 he_v117 hinv18 e_v117 s18 v109 v111 v112 v113 v91
  pat_same v115 v117 with h_v115 h_v117 using hinv19 else hinv19 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  pat_same v116 a3 with h_v116 h_a3 using hinv19 else hinv19 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s19 1#u32 (1) (by scalar_tac) hinv19 h64 as ⟨v118, s20, hinv20, h_v118⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 dropping h_v115 h_v116 h_v117 hinv19 s19 v115 v116 v117
  pat_same v84 v118 with h_v84 h_v118 using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  step as ⟨e_v119, he_v119⟩
  store_step with CtorSpec.eo__3d.construct s20 e_v119 (by rw [he_v119]; exact empty_args) hinv20 h64 as ⟨v119, s21, hinv21, h_v119⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v118 h_v84 he_v119 hinv20 e_v119 s20 v118 v84
  step as ⟨e_v120, he_v120⟩
  store_step with CtorSpec.eo_bvxor.construct s21 e_v120 (by rw [he_v120]; exact empty_args) hinv21 h64 as ⟨v120, s22, hinv22, h_v120⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 dropping he_v120 hinv21 e_v120 s21
  step as ⟨e_v121, he_v121⟩
  store_step with CtorSpec.eo_bvxor.construct s22 e_v121 (by rw [he_v121]; exact empty_args) hinv22 h64 as ⟨v121, s23, hinv23, h_v121⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 dropping he_v121 hinv22 e_v121 s22
  step as ⟨e_v122, he_v122⟩
  store_step with CtorSpec.eo_concat.construct s23 e_v122 (by rw [he_v122]; exact empty_args) hinv23 h64 as ⟨v122, s24, hinv24, h_v122⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 dropping he_v122 hinv23 e_v122 s23
  store_step with Store.apply_rep s24 v122 a3 _ _ hinv24 h64 h_v122 h_a3 (by ns_tac) (by ns_tac) as ⟨v123, s25, hinv25, h_v123⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 dropping h_v122 hinv24 s24 v122
  step as ⟨e_v124, he_v124⟩
  store_step with CtorSpec.eo_concat.construct s25 e_v124 (by rw [he_v124]; exact empty_args) hinv25 h64 as ⟨v124, s26, hinv26, h_v124⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 h_v123 dropping he_v124 hinv25 e_v124 s25
  store_step with Store.apply_rep s26 v124 a2 _ _ hinv26 h64 h_v124 h_a2 (by ns_tac) (by ns_tac) as ⟨v125, s27, hinv27, h_v125⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 h_v123 dropping h_v124 hinv26 s26 v124
  store_step with Store.apply_rep s27 v125 a4 _ _ hinv27 h64 h_v125 h_a4 (by ns_tac) (by ns_tac) as ⟨v126, s28, hinv28, h_v126⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 h_v123 dropping h_v125 hinv27 s27 v125
  store_step with Store.apply_rep s28 v123 v126 _ _ hinv28 h64 h_v123 h_v126 (by ns_tac) (by ns_tac) as ⟨v127, s29, hinv29, h_v127⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 h_v121 dropping h_v123 h_v126 hinv28 s28 v123 v126
  store_step with Store.apply_rep s29 v121 v127 _ _ hinv29 h64 h_v121 h_v127 (by ns_tac) (by ns_tac) as ⟨v128, s30, hinv30, h_v128⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 dropping h_v121 h_v127 hinv29 s29 v121 v127
  store_step with Store.apply_rep s30 v128 a1 _ _ hinv30 h64 h_v128 h_a1 (by ns_tac) (by ns_tac) as ⟨v129, s31, hinv31, h_v129⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 h_v120 dropping h_v128 hinv30 s30 v128
  step as ⟨e_v130, he_v130⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s31 e_v130 (by rw [he_v130]; rfl) h_v120 h_a0 h_v129 hinv31 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v130, s32, hinv32, h_v130⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v119 dropping h_v120 h_v129 he_v130 hinv31 e_v130 s31 v120 v129
  store_step with Store.apply_mk_rep s32 v119 v130 _ _ hinv32 h64 h_v119 h_v130 as ⟨v131, s33, hinv33, h_v131⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v119 h_v130 hinv32 s32 v119 v130
  step as ⟨e_v132, he_v132⟩
  store_step with CtorSpec.eo_concat.construct s33 e_v132 (by rw [he_v132]; exact empty_args) hinv33 h64 as ⟨v132, s34, hinv34, h_v132⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 dropping he_v132 hinv33 e_v132 s33
  step as ⟨e_v133, he_v133⟩
  store_step with CtorSpec.eo_bvxor.construct s34 e_v133 (by rw [he_v133]; exact empty_args) hinv34 h64 as ⟨v133, s35, hinv35, h_v133⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 dropping he_v133 hinv34 e_v133 s34
  step as ⟨e_v134, he_v134⟩
  store_step with CtorSpec.eo_extract.construct s35 e_v134 (by rw [he_v134]; rfl) h_a5 h_a6 hinv35 h64 as ⟨v134, s36, hinv36, h_v134⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 dropping he_v134 hinv35 e_v134 s35
  step as ⟨e_v135, he_v135⟩
  store_step with CtorSpec.eo_bvxor.construct s36 e_v135 (by rw [he_v135]; exact empty_args) hinv36 h64 as ⟨v135, s37, hinv37, h_v135⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 h_v134 dropping he_v135 hinv36 e_v135 s36
  step as ⟨e_v136, he_v136⟩
  store_step with CtorSpec.eo_bvxor.construct s37 e_v136 (by rw [he_v136]; exact empty_args) hinv37 h64 as ⟨v136, s38, hinv38, h_v136⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 h_v134 h_v135 dropping he_v136 hinv37 e_v136 s37
  step as ⟨e_v137, he_v137⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s38 e_v137 (by rw [he_v137]; rfl) h_v136 h_a0 h_a1 hinv38 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v137, s39, hinv39, h_v137⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 h_v134 h_v135 dropping h_v136 he_v137 hinv38 e_v137 s38 v136
  step as ⟨e_v138, he_v138⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s39 e_v138 (by rw [he_v138]; rfl) h_v135 h_v137 hinv39 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v138, s40, hinv40, h_v138⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 h_v134 dropping h_v135 h_v137 he_v138 hinv39 e_v138 s39 v135 v137
  store_step with Store.apply_mk_rep s40 v134 v138 _ _ hinv40 h64 h_v134 h_v138 as ⟨v139, s41, hinv41, h_v139⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v133 dropping h_v134 h_v138 hinv40 s40 v134 v138
  store_step with Store.apply_mk_rep s41 v133 v139 _ _ hinv41 h64 h_v133 h_v139 as ⟨v140, s42, hinv42, h_v140⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 dropping h_v133 h_v139 hinv41 s41 v133 v139
  step as ⟨e_v141, he_v141⟩
  store_step with CtorSpec.eo_bvxor.construct s42 e_v141 (by rw [he_v141]; exact empty_args) hinv42 h64 as ⟨v141, s43, hinv43, h_v141⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v140 dropping he_v141 hinv42 e_v141 s42
  store_step with Store.apply_rep s43 v141 a3 _ _ hinv43 h64 h_v141 h_a3 (by ns_tac) (by ns_tac) as ⟨v142, s44, hinv44, h_v142⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v140 dropping h_a3 h_v141 hinv43 s43 v141
  step as ⟨e_v143, he_v143⟩
  store_step with CtorSpec.eo_bvxor.construct s44 e_v143 (by rw [he_v143]; exact empty_args) hinv44 h64 as ⟨v143, s45, hinv45, h_v143⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v131 h_v132 h_v140 h_v142 dropping he_v143 hinv44 e_v143 s44
  step as ⟨e_v144, he_v144⟩
  store_step with CtorSpec.eo_extract.construct s45 e_v144 (by rw [he_v144]; rfl) h_a5 h_a6 hinv45 h64 as ⟨v144, s46, hinv46, h_v144⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 dropping h_a5 h_a6 he_v144 hinv45 e_v144 s45
  step as ⟨e_v145, he_v145⟩
  store_step with CtorSpec.eo_bvxor.construct s46 e_v145 (by rw [he_v145]; exact empty_args) hinv46 h64 as ⟨v145, s47, hinv47, h_v145⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 h_v144 dropping he_v145 hinv46 e_v145 s46
  step as ⟨e_v146, he_v146⟩
  store_step with CtorSpec.eo_bvxor.construct s47 e_v146 (by rw [he_v146]; exact empty_args) hinv47 h64 as ⟨v146, s48, hinv48, h_v146⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 h_v144 h_v145 dropping he_v146 hinv47 e_v146 s47
  step as ⟨e_v147, he_v147⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s48 e_v147 (by rw [he_v147]; rfl) h_v146 h_a0 h_a1 hinv48 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v147, s49, hinv49, h_v147⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 h_v144 h_v145 dropping h_v146 he_v147 hinv48 e_v147 s48 v146
  step as ⟨e_v148, he_v148⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s49 e_v148 (by rw [he_v148]; rfl) h_v145 h_v147 hinv49 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v148, s50, hinv50, h_v148⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 h_v144 dropping h_v145 h_v147 he_v148 hinv49 e_v148 s49 v145 v147
  store_step with Store.apply_mk_rep s50 v144 v148 _ _ hinv50 h64 h_v144 h_v148 as ⟨v149, s51, hinv51, h_v149⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 dropping h_v144 h_v148 hinv50 s50 v144 v148
  store_step with ih.eo__24eo_5ftypeof s51 v149 _ hinv51 h64 (hG.rem hrem) h_v149 as ⟨v150, s52, hinv52, h_v150⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 h_v143 dropping h_v149 hinv51 s51 v149
  store_step with ih.eo__24eo_5fnil s52 v143 v150 _ _ hinv52 h64 (hG.rem hrem) h_v143 h_v150 as ⟨v151, s53, hinv53, h_v151⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 h_v142 dropping h_v143 h_v150 hinv52 s52 v143 v150
  store_step with Store.apply_mk_rep s53 v142 v151 _ _ hinv53 h64 h_v142 h_v151 as ⟨v152, s54, hinv54, h_v152⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 h_v140 dropping h_v142 h_v151 hinv53 s53 v142 v151
  store_step with Store.apply_mk_rep s54 v140 v152 _ _ hinv54 h64 h_v140 h_v152 as ⟨v153, s55, hinv55, h_v153⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v132 dropping h_v140 h_v152 hinv54 s54 v140 v152
  store_step with Store.apply_mk_rep s55 v132 v153 _ _ hinv55 h64 h_v132 h_v153 as ⟨v154, s56, hinv56, h_v154⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 dropping h_v132 h_v153 hinv55 s55 v132 v153
  step as ⟨e_v155, he_v155⟩
  store_step with CtorSpec.eo_concat.construct s56 e_v155 (by rw [he_v155]; exact empty_args) hinv56 h64 as ⟨v155, s57, hinv57, h_v155⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 dropping he_v155 hinv56 e_v155 s56
  step as ⟨e_v156, he_v156⟩
  store_step with CtorSpec.eo_bvxor.construct s57 e_v156 (by rw [he_v156]; exact empty_args) hinv57 h64 as ⟨v156, s58, hinv58, h_v156⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 dropping he_v156 hinv57 e_v156 s57
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by scalar_tac) hinv58 h64 as ⟨v157, s59, hinv59, h_v157⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 dropping hinv58 s58
  step as ⟨e_v158, he_v158⟩
  store_step with CtorSpec.eo_extract.construct s59 e_v158 (by rw [he_v158]; rfl) h_a7 h_v157 hinv59 h64 as ⟨v158, s60, hinv60, h_v158⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 dropping h_v157 he_v158 hinv59 e_v158 s59 v157
  step as ⟨e_v159, he_v159⟩
  store_step with CtorSpec.eo_bvxor.construct s60 e_v159 (by rw [he_v159]; exact empty_args) hinv60 h64 as ⟨v159, s61, hinv61, h_v159⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 h_v158 dropping he_v159 hinv60 e_v159 s60
  step as ⟨e_v160, he_v160⟩
  store_step with CtorSpec.eo_bvxor.construct s61 e_v160 (by rw [he_v160]; exact empty_args) hinv61 h64 as ⟨v160, s62, hinv62, h_v160⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 h_v158 h_v159 dropping he_v160 hinv61 e_v160 s61
  step as ⟨e_v161, he_v161⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s62 e_v161 (by rw [he_v161]; rfl) h_v160 h_a0 h_a1 hinv62 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v161, s63, hinv63, h_v161⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 h_v158 h_v159 dropping h_v160 he_v161 hinv62 e_v161 s62 v160
  step as ⟨e_v162, he_v162⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s63 e_v162 (by rw [he_v162]; rfl) h_v159 h_v161 hinv63 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v162, s64, hinv64, h_v162⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 h_v158 dropping h_v159 h_v161 he_v162 hinv63 e_v162 s63 v159 v161
  store_step with Store.apply_mk_rep s64 v158 v162 _ _ hinv64 h64 h_v158 h_v162 as ⟨v163, s65, hinv65, h_v163⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v156 dropping h_v158 h_v162 hinv64 s64 v158 v162
  store_step with Store.apply_mk_rep s65 v156 v163 _ _ hinv65 h64 h_v156 h_v163 as ⟨v164, s66, hinv66, h_v164⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 dropping h_v156 h_v163 hinv65 s65 v156 v163
  step as ⟨e_v165, he_v165⟩
  store_step with CtorSpec.eo_bvxor.construct s66 e_v165 (by rw [he_v165]; exact empty_args) hinv66 h64 as ⟨v165, s67, hinv67, h_v165⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v164 dropping he_v165 hinv66 e_v165 s66
  step as ⟨e_v166, he_v166⟩
  store_step with CtorSpec.eo_concat.construct s67 e_v166 (by rw [he_v166]; exact empty_args) hinv67 h64 as ⟨v166, s68, hinv68, h_v166⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v164 h_v165 dropping he_v166 hinv67 e_v166 s67
  step as ⟨e_v167, he_v167⟩
  store_step with CtorSpec.eo_concat.construct s68 e_v167 (by rw [he_v167]; exact empty_args) hinv68 h64 as ⟨v167, s69, hinv69, h_v167⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_v131 h_v154 h_v155 h_v164 h_v165 h_v166 dropping he_v167 hinv68 e_v167 s68
  store_step with Store.apply_rep s69 v167 a2 _ _ hinv69 h64 h_v167 h_a2 (by ns_tac) (by ns_tac) as ⟨v168, s70, hinv70, h_v168⟩ growing hG carrying h_a0 h_a1 h_a4 h_a7 h_v131 h_v154 h_v155 h_v164 h_v165 h_v166 dropping h_a2 h_v167 hinv69 s69 v167
  store_step with Store.apply_rep s70 v168 a4 _ _ hinv70 h64 h_v168 h_a4 (by ns_tac) (by ns_tac) as ⟨v169, s71, hinv71, h_v169⟩ growing hG carrying h_a0 h_a1 h_a7 h_v131 h_v154 h_v155 h_v164 h_v165 h_v166 dropping h_a4 h_v168 hinv70 s70 v168
  step as ⟨e_v170, he_v170⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s71 e_v170 (by rw [he_v170]; rfl) h_v166 h_v169 hinv71 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v170, s72, hinv72, h_v170⟩ growing hG carrying h_a0 h_a1 h_a7 h_v131 h_v154 h_v155 h_v164 h_v165 dropping h_v166 h_v169 he_v170 hinv71 e_v170 s71 v166 v169
  store_step with Store.apply_mk_rep s72 v165 v170 _ _ hinv72 h64 h_v165 h_v170 as ⟨v171, s73, hinv73, h_v171⟩ growing hG carrying h_a0 h_a1 h_a7 h_v131 h_v154 h_v155 h_v164 dropping h_v165 h_v170 hinv72 s72 v165 v170
  step as ⟨e_v172, he_v172⟩
  store_step with CtorSpec.eo_bvxor.construct s73 e_v172 (by rw [he_v172]; exact empty_args) hinv73 h64 as ⟨v172, s74, hinv74, h_v172⟩ growing hG carrying h_a0 h_a1 h_a7 h_v131 h_v154 h_v155 h_v164 h_v171 dropping he_v172 hinv73 e_v172 s73
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s74 0#u32 (0) (by scalar_tac) hinv74 h64 as ⟨v173, s75, hinv75, h_v173⟩ growing hG carrying h_a0 h_a1 h_a7 h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 dropping hinv74 s74
  step as ⟨e_v174, he_v174⟩
  store_step with CtorSpec.eo_extract.construct s75 e_v174 (by rw [he_v174]; rfl) h_a7 h_v173 hinv75 h64 as ⟨v174, s76, hinv76, h_v174⟩ growing hG carrying h_a0 h_a1 h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 dropping h_a7 h_v173 he_v174 hinv75 e_v174 s75 v173
  step as ⟨e_v175, he_v175⟩
  store_step with CtorSpec.eo_bvxor.construct s76 e_v175 (by rw [he_v175]; exact empty_args) hinv76 h64 as ⟨v175, s77, hinv77, h_v175⟩ growing hG carrying h_a0 h_a1 h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 h_v174 dropping he_v175 hinv76 e_v175 s76
  step as ⟨e_v176, he_v176⟩
  store_step with CtorSpec.eo_bvxor.construct s77 e_v176 (by rw [he_v176]; exact empty_args) hinv77 h64 as ⟨v176, s78, hinv78, h_v176⟩ growing hG carrying h_a0 h_a1 h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 h_v174 h_v175 dropping he_v176 hinv77 e_v176 s77
  step as ⟨e_v177, he_v177⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s78 e_v177 (by rw [he_v177]; rfl) h_v176 h_a0 h_a1 hinv78 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v177, s79, hinv79, h_v177⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 h_v174 h_v175 dropping h_a0 h_a1 h_v176 he_v177 hinv78 e_v177 s78 v176
  step as ⟨e_v178, he_v178⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s79 e_v178 (by rw [he_v178]; rfl) h_v175 h_v177 hinv79 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v178, s80, hinv80, h_v178⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 h_v174 dropping h_v175 h_v177 he_v178 hinv79 e_v178 s79 v175 v177
  store_step with Store.apply_mk_rep s80 v174 v178 _ _ hinv80 h64 h_v174 h_v178 as ⟨v179, s81, hinv81, h_v179⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 dropping h_v174 h_v178 hinv80 s80 v174 v178
  store_step with ih.eo__24eo_5ftypeof s81 v179 _ hinv81 h64 (hG.rem hrem) h_v179 as ⟨v180, s82, hinv82, h_v180⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 h_v171 h_v172 dropping h_v179 hinv81 s81 v179
  store_step with ih.eo__24eo_5fnil s82 v172 v180 _ _ hinv82 h64 (hG.rem hrem) h_v172 h_v180 as ⟨v181, s83, hinv83, h_v181⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 h_v171 dropping h_v172 h_v180 hinv82 s82 v172 v180
  store_step with Store.apply_mk_rep s83 v171 v181 _ _ hinv83 h64 h_v171 h_v181 as ⟨v182, s84, hinv84, h_v182⟩ growing hG carrying h_v131 h_v154 h_v155 h_v164 dropping h_v171 h_v181 hinv83 s83 v171 v181
  store_step with Store.apply_mk_rep s84 v164 v182 _ _ hinv84 h64 h_v164 h_v182 as ⟨v183, s85, hinv85, h_v183⟩ growing hG carrying h_v131 h_v154 h_v155 dropping h_v164 h_v182 hinv84 s84 v164 v182
  store_step with Store.apply_mk_rep s85 v155 v183 _ _ hinv85 h64 h_v155 h_v183 as ⟨v184, s86, hinv86, h_v184⟩ growing hG carrying h_v131 h_v154 dropping h_v155 h_v183 hinv85 s85 v155 v183
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s86 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv86 h64 as ⟨v185, s87, hinv87, h_v185⟩ growing hG carrying h_v131 h_v154 h_v184 dropping hinv86 s86
  store_step with Store.apply_mk_rep s87 v184 v185 _ _ hinv87 h64 h_v184 h_v185 as ⟨v186, s88, hinv88, h_v186⟩ growing hG carrying h_v131 h_v154 dropping h_v184 h_v185 hinv87 s87 v184 v185
  store_step with Store.apply_mk_rep s88 v154 v186 _ _ hinv88 h64 h_v154 h_v186 as ⟨v187, s89, hinv89, h_v187⟩ growing hG carrying h_v131 dropping h_v154 h_v186 hinv88 s88 v154 v186
  store_step with Store.apply_mk_rep s89 v131 v187 _ _ hinv89 h64 h_v131 h_v187 as ⟨v188, s90, hinv90, h_v188⟩ growing hG carrying dropping h_v131 h_v187 hinv89 s89 v131 v187
  case_done hinv90 hG with h_v188 in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v41 hn_v42 hn_v44 hn_v45 hn_v48 hn_v49 hn_v51 hn_v52 hn_v55 hn_v56 hn_v59 hn_v60 hn_v62 hn_v63 hn_v66 hn_v67 hn_v69 hn_v70 hn_v76 hn_v77 hn_v79 hn_v80 hn_v83 hn_v84 hn_v86 hn_v87 hn_v90 hn_v91 hn_v93 hn_v94 hn_v97 hn_v98 hn_v101 hn_v102 hn_v104 hn_v105 hn_v108 hn_v109 hn_v111 hn_v112 hn_v115 hn_v116

set_option maxHeartbeats 4000000 in
/-- logos's `__eo_prog_bv_xor_concat_pullup2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) (hw_a10 : Valid.valid x_a10) :
    __eo_prog_bv_xor_concat_pullup2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else if x_a7 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_concat_pullup2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_concat_pullup2
  unfold EoCases.__eo_prog_bv_xor_concat_pullup2.case_0
  logos_eq

set_option maxHeartbeats 4000000 in
theorem body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9) (by valid_tac hinv h_a10)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  stuck_check h_a7 : x_a7 as hn_a7 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hc0 in EoCases.__eo_prog_bv_xor_concat_pullup2.case_0

set_option maxHeartbeats 4000000 in
theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10
  unfold eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn) (by congr_one h_a10 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
