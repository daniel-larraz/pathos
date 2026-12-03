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

set_option maxHeartbeats 6000000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (h_a11 : Represents.rep s a11 x_a11) (h_a12 : Represents.rep s a12 x_a12) (h_a13 : Represents.rep s a13 x_a13) (h_a14 : Represents.rep s a14 x_a14) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) (hn_a8 : x_a8 ≠ Eo.Term.Stuck) (hn_a9 : x_a9 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_concat_pullup3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_concat_pullup3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a10 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__3d.construct s e_v8 (by rw [he_v8]; exact empty_args) hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v4 h_v6 h_v7 dropping h_a10 h_v1 h_v3 he_v8 e_v8 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v7 a5 with h_v7 h_a5 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v15, he_v15⟩
  store_step with CtorSpec.eo__2d.construct s1 e_v15 (by rw [he_v15]; exact empty_args) hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 he_v15 hinv1 e_v15 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__2b.construct s2 e_v22 (by rw [he_v22]; exact empty_args) hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v18 h_v20 h_v21 dropping h_v13 h_v14 h_v15 h_v17 he_v22 hinv2 e_v22 s2 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__40bvsize.construct s3 e_v26 (by rw [he_v26]; exact empty_args) hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 he_v26 hinv3 e_v26 s3 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v25 a4 with h_v25 h_a4 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v18 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__2b.construct s4 e_v33 (by rw [he_v33]; exact empty_args) hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v29 h_v31 h_v32 dropping h_v18 h_v24 h_v25 h_v26 h_v28 he_v33 hinv4 e_v33 s4 v18 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo__40bvsize.construct s5 e_v37 (by rw [he_v37]; exact empty_args) hinv5 h64 as ⟨v37, s6, hinv6, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v29 h_v35 h_v36 dropping h_v31 h_v32 h_v33 he_v37 hinv5 e_v37 s5 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v36 a2 with h_v36 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v29 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v44, he_v44⟩
  store_step with CtorSpec.eo__2b.construct s6 e_v44 (by rw [he_v44]; exact empty_args) hinv6 h64 as ⟨v44, s7, hinv7, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v40 h_v42 h_v43 dropping h_v29 h_v35 h_v36 h_v37 h_v39 he_v44 hinv6 e_v44 s6 v29 v35 v36 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v48, he_v48⟩
  store_step with CtorSpec.eo__40bvsize.construct s7 e_v48 (by rw [he_v48]; exact empty_args) hinv7 h64 as ⟨v48, s8, hinv8, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v40 h_v46 h_v47 dropping h_v42 h_v43 h_v44 he_v48 hinv7 e_v48 s7 v42 v43 v44
  pat_same v46 v48 with h_v46 h_v48 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v47 a3 with h_v47 h_a3 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by scalar_tac) hinv8 h64 as ⟨v49, s9, hinv9, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 h_v40 dropping h_v46 h_v47 h_v48 hinv8 s8 v46 v47 v48
  pat_same v40 v49 with h_v40 h_v49 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 1#u32 (1) (by scalar_tac) hinv9 h64 as ⟨v50, s10, hinv10, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a11 h_a12 h_a13 h_a14 h_v11 dropping h_v40 h_v49 hinv9 s9 v40 v49
  pat_same v11 v50 with h_v11 h_v50 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a11 as ⟨v52, x_v52, h_v52⟩ else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v52 as ⟨v54, v55, x_v54, x_v55, h_v54, h_v55, hn_v54, hn_v55⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v54 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v59, he_v59⟩
  store_step with CtorSpec.eo__3d.construct s10 e_v59 (by rw [he_v59]; exact empty_args) hinv10 h64 as ⟨v59, s11, hinv11, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v55 h_v57 h_v58 dropping h_a11 h_v11 h_v50 h_v52 h_v54 he_v59 hinv10 e_v59 s10 v11 v50 v52 v54
  pat_same v57 v59 with h_v57 h_v59 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v58 a6 with h_v58 h_a6 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v55 as ⟨v61, v62, x_v61, x_v62, h_v61, h_v62, hn_v61, hn_v62⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v61 as ⟨v64, v65, x_v64, x_v65, h_v64, h_v65, hn_v64, hn_v65⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v66, he_v66⟩
  store_step with CtorSpec.eo__2b.construct s11 e_v66 (by rw [he_v66]; exact empty_args) hinv11 h64 as ⟨v66, s12, hinv12, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v62 h_v64 h_v65 dropping h_v55 h_v57 h_v58 h_v59 h_v61 he_v66 hinv11 e_v66 s11 v55 v57 v58 v59 v61
  pat_same v64 v66 with h_v64 h_v66 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v65 as ⟨v68, v69, x_v68, x_v69, h_v68, h_v69, hn_v68, hn_v69⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v70, he_v70⟩
  store_step with CtorSpec.eo__40bvsize.construct s12 e_v70 (by rw [he_v70]; exact empty_args) hinv12 h64 as ⟨v70, s13, hinv13, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v62 h_v68 h_v69 dropping h_v64 h_v65 h_v66 he_v70 hinv12 e_v70 s12 v64 v65 v66
  pat_same v68 v70 with h_v68 h_v70 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v69 a2 with h_v69 h_a2 using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v62 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v72 as ⟨v75, v76, x_v75, x_v76, h_v75, h_v76, hn_v75, hn_v76⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v77, he_v77⟩
  store_step with CtorSpec.eo__2b.construct s13 e_v77 (by rw [he_v77]; exact empty_args) hinv13 h64 as ⟨v77, s14, hinv14, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v73 h_v75 h_v76 dropping h_v62 h_v68 h_v69 h_v70 h_v72 he_v77 hinv13 e_v77 s13 v62 v68 v69 v70 v72
  pat_same v75 v77 with h_v75 h_v77 using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v76 as ⟨v79, v80, x_v79, x_v80, h_v79, h_v80, hn_v79, hn_v80⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v81, he_v81⟩
  store_step with CtorSpec.eo__40bvsize.construct s14 e_v81 (by rw [he_v81]; exact empty_args) hinv14 h64 as ⟨v81, s15, hinv15, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v73 h_v79 h_v80 dropping h_v75 h_v76 h_v77 he_v81 hinv14 e_v81 s14 v75 v76 v77
  pat_same v79 v81 with h_v79 h_v81 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v80 a4 with h_v80 h_a4 using hinv15 else hinv15 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by scalar_tac) hinv15 h64 as ⟨v82, s16, hinv16, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a12 h_a13 h_a14 h_v73 dropping h_v79 h_v80 h_v81 hinv15 s15 v79 v80 v81
  pat_same v73 v82 with h_v73 h_v82 using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a12 as ⟨v84, x_v84, h_v84⟩ else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v84 as ⟨v86, v87, x_v86, x_v87, h_v86, h_v87, hn_v86, hn_v87⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v86 as ⟨v89, v90, x_v89, x_v90, h_v89, h_v90, hn_v89, hn_v90⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v91, he_v91⟩
  store_step with CtorSpec.eo__3d.construct s16 e_v91 (by rw [he_v91]; exact empty_args) hinv16 h64 as ⟨v91, s17, hinv17, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v87 h_v89 h_v90 dropping h_a12 h_v73 h_v82 h_v84 h_v86 he_v91 hinv16 e_v91 s16 v73 v82 v84 v86
  pat_same v89 v91 with h_v89 h_v91 using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v90 a7 with h_v90 h_a7 using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v87 as ⟨v93, v94, x_v93, x_v94, h_v93, h_v94, hn_v93, hn_v94⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v93 as ⟨v96, v97, x_v96, x_v97, h_v96, h_v97, hn_v96, hn_v97⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v98, he_v98⟩
  store_step with CtorSpec.eo__2d.construct s17 e_v98 (by rw [he_v98]; exact empty_args) hinv17 h64 as ⟨v98, s18, hinv18, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v96 h_v97 dropping h_v87 h_v89 h_v90 h_v91 h_v93 he_v98 hinv17 e_v98 s17 v87 v89 v90 v91 v93
  pat_same v96 v98 with h_v96 h_v98 using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v97 as ⟨v100, v101, x_v100, x_v101, h_v100, h_v101, hn_v100, hn_v101⟩ using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v100 as ⟨v103, v104, x_v103, x_v104, h_v103, h_v104, hn_v103, hn_v104⟩ using hinv18 else hinv18 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v105, he_v105⟩
  store_step with CtorSpec.eo__2b.construct s18 e_v105 (by rw [he_v105]; exact empty_args) hinv18 h64 as ⟨v105, s19, hinv19, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v101 h_v103 h_v104 dropping h_v100 h_v96 h_v97 h_v98 he_v105 hinv18 e_v105 s18 v100 v96 v97 v98
  pat_same v103 v105 with h_v103 h_v105 using hinv19 else hinv19 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v104 as ⟨v107, v108, x_v107, x_v108, h_v107, h_v108, hn_v107, hn_v108⟩ using hinv19 else hinv19 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v109, he_v109⟩
  store_step with CtorSpec.eo__40bvsize.construct s19 e_v109 (by rw [he_v109]; exact empty_args) hinv19 h64 as ⟨v109, s20, hinv20, h_v109⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v101 h_v107 h_v108 dropping h_v103 h_v104 h_v105 he_v109 hinv19 e_v109 s19 v103 v104 v105
  pat_same v107 v109 with h_v107 h_v109 using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v108 a2 with h_v108 h_a2 using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v101 as ⟨v111, v112, x_v111, x_v112, h_v111, h_v112, hn_v111, hn_v112⟩ using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v111 as ⟨v114, v115, x_v114, x_v115, h_v114, h_v115, hn_v114, hn_v115⟩ using hinv20 else hinv20 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v116, he_v116⟩
  store_step with CtorSpec.eo__2b.construct s20 e_v116 (by rw [he_v116]; exact empty_args) hinv20 h64 as ⟨v116, s21, hinv21, h_v116⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v112 h_v114 h_v115 dropping h_v101 h_v107 h_v108 h_v109 h_v111 he_v116 hinv20 e_v116 s20 v101 v107 v108 v109 v111
  pat_same v114 v116 with h_v114 h_v116 using hinv21 else hinv21 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v115 as ⟨v118, v119, x_v118, x_v119, h_v118, h_v119, hn_v118, hn_v119⟩ using hinv21 else hinv21 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v120, he_v120⟩
  store_step with CtorSpec.eo__40bvsize.construct s21 e_v120 (by rw [he_v120]; exact empty_args) hinv21 h64 as ⟨v120, s22, hinv22, h_v120⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v112 h_v118 h_v119 dropping h_v114 h_v115 h_v116 he_v120 hinv21 e_v120 s21 v114 v115 v116
  pat_same v118 v120 with h_v118 h_v120 using hinv22 else hinv22 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v119 a4 with h_v119 h_a4 using hinv22 else hinv22 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s22 0#u32 (0) (by scalar_tac) hinv22 h64 as ⟨v121, s23, hinv23, h_v121⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 h_v112 dropping h_v118 h_v119 h_v120 hinv22 s22 v118 v119 v120
  pat_same v112 v121 with h_v112 h_v121 using hinv23 else hinv23 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s23 1#u32 (1) (by scalar_tac) hinv23 h64 as ⟨v122, s24, hinv24, h_v122⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a13 h_a14 h_v94 dropping h_v112 h_v121 hinv23 s23 v112 v121
  pat_same v94 v122 with h_v94 h_v122 using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a13 as ⟨v124, x_v124, h_v124⟩ else hinv24 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v124 as ⟨v126, v127, x_v126, x_v127, h_v126, h_v127, hn_v126, hn_v127⟩ using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v126 as ⟨v129, v130, x_v129, x_v130, h_v129, h_v130, hn_v129, hn_v130⟩ using hinv24 else hinv24 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v131, he_v131⟩
  store_step with CtorSpec.eo__3d.construct s24 e_v131 (by rw [he_v131]; exact empty_args) hinv24 h64 as ⟨v131, s25, hinv25, h_v131⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a14 h_v127 h_v129 h_v130 dropping h_a13 h_v122 h_v124 h_v126 h_v94 he_v131 hinv24 e_v131 s24 v122 v124 v126 v94
  pat_same v129 v131 with h_v129 h_v131 using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v130 a8 with h_v130 h_a8 using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v127 as ⟨v133, v134, x_v133, x_v134, h_v133, h_v134, hn_v133, hn_v134⟩ using hinv25 else hinv25 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v135, he_v135⟩
  store_step with CtorSpec.eo__40bvsize.construct s25 e_v135 (by rw [he_v135]; exact empty_args) hinv25 h64 as ⟨v135, s26, hinv26, h_v135⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a14 h_v133 h_v134 dropping h_v127 h_v129 h_v130 h_v131 he_v135 hinv25 e_v135 s25 v127 v129 v130 v131
  pat_same v133 v135 with h_v133 h_v135 using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v134 a4 with h_v134 h_a4 using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a14 as ⟨v137, x_v137, h_v137⟩ else hinv26 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v137 as ⟨v139, v140, x_v139, x_v140, h_v139, h_v140, hn_v139, hn_v140⟩ using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v139 as ⟨v142, v143, x_v142, x_v143, h_v142, h_v143, hn_v142, hn_v143⟩ using hinv26 else hinv26 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v144, he_v144⟩
  store_step with CtorSpec.eo__3d.construct s26 e_v144 (by rw [he_v144]; exact empty_args) hinv26 h64 as ⟨v144, s27, hinv27, h_v144⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v140 h_v142 h_v143 dropping h_a14 h_v133 h_v134 h_v135 h_v137 h_v139 he_v144 hinv26 e_v144 s26 v133 v134 v135 v137 v139
  pat_same v142 v144 with h_v142 h_v144 using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v143 a9 with h_v143 h_a9 using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v140 as ⟨v146, v147, x_v146, x_v147, h_v146, h_v147, hn_v146, hn_v147⟩ using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v146 as ⟨v149, v150, x_v149, x_v150, h_v149, h_v150, hn_v149, hn_v150⟩ using hinv27 else hinv27 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v151, he_v151⟩
  store_step with CtorSpec.eo__2d.construct s27 e_v151 (by rw [he_v151]; exact empty_args) hinv27 h64 as ⟨v151, s28, hinv28, h_v151⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v147 h_v149 h_v150 dropping h_v140 h_v142 h_v143 h_v144 h_v146 he_v151 hinv27 e_v151 s27 v140 v142 v143 v144 v146
  pat_same v149 v151 with h_v149 h_v151 using hinv28 else hinv28 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_unapply h_v150 as ⟨v153, v154, x_v153, x_v154, h_v153, h_v154, hn_v153, hn_v154⟩ using hinv28 else hinv28 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v155, he_v155⟩
  store_step with CtorSpec.eo__40bvsize.construct s28 e_v155 (by rw [he_v155]; exact empty_args) hinv28 h64 as ⟨v155, s29, hinv29, h_v155⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v147 h_v153 h_v154 dropping h_v149 h_v150 h_v151 he_v155 hinv28 e_v155 s28 v149 v150 v151
  pat_same v153 v155 with h_v153 h_v155 using hinv29 else hinv29 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  pat_same v154 a4 with h_v154 h_a4 using hinv29 else hinv29 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s29 1#u32 (1) (by scalar_tac) hinv29 h64 as ⟨v156, s30, hinv30, h_v156⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v147 dropping h_v153 h_v154 h_v155 hinv29 s29 v153 v154 v155
  pat_same v147 v156 with h_v147 h_v156 using hinv30 else hinv30 hG in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  step as ⟨e_v157, he_v157⟩
  store_step with CtorSpec.eo__3d.construct s30 e_v157 (by rw [he_v157]; exact empty_args) hinv30 h64 as ⟨v157, s31, hinv31, h_v157⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 dropping h_v147 h_v156 he_v157 hinv30 e_v157 s30 v147 v156
  step as ⟨e_v158, he_v158⟩
  store_step with CtorSpec.eo_bvxor.construct s31 e_v158 (by rw [he_v158]; exact empty_args) hinv31 h64 as ⟨v158, s32, hinv32, h_v158⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 dropping he_v158 hinv31 e_v158 s31
  step as ⟨e_v159, he_v159⟩
  store_step with CtorSpec.eo_bvxor.construct s32 e_v159 (by rw [he_v159]; exact empty_args) hinv32 h64 as ⟨v159, s33, hinv33, h_v159⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 dropping he_v159 hinv32 e_v159 s32
  step as ⟨e_v160, he_v160⟩
  store_step with CtorSpec.eo_concat.construct s33 e_v160 (by rw [he_v160]; exact empty_args) hinv33 h64 as ⟨v160, s34, hinv34, h_v160⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 dropping he_v160 hinv33 e_v160 s33
  store_step with Store.apply_rep s34 v160 a3 _ _ hinv34 h64 h_v160 h_a3 (by ns_tac) (by ns_tac) as ⟨v161, s35, hinv35, h_v161⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 dropping h_v160 hinv34 s34 v160
  step as ⟨e_v162, he_v162⟩
  store_step with CtorSpec.eo_concat.construct s35 e_v162 (by rw [he_v162]; exact empty_args) hinv35 h64 as ⟨v162, s36, hinv36, h_v162⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 dropping he_v162 hinv35 e_v162 s35
  store_step with Store.apply_rep s36 v162 a2 _ _ hinv36 h64 h_v162 h_a2 (by ns_tac) (by ns_tac) as ⟨v163, s37, hinv37, h_v163⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 dropping h_v162 hinv36 s36 v162
  step as ⟨e_v164, he_v164⟩
  store_step with CtorSpec.eo_concat.construct s37 e_v164 (by rw [he_v164]; exact empty_args) hinv37 h64 as ⟨v164, s38, hinv38, h_v164⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 h_v163 dropping he_v164 hinv37 e_v164 s37
  store_step with Store.apply_rep s38 v164 a4 _ _ hinv38 h64 h_v164 h_a4 (by ns_tac) (by ns_tac) as ⟨v165, s39, hinv39, h_v165⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 h_v163 dropping h_v164 hinv38 s38 v164
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s39 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv39 h64 as ⟨v166, s40, hinv40, h_v166⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 h_v163 h_v165 dropping hinv39 s39
  store_step with Store.apply_rep s40 v165 v166 _ _ hinv40 h64 h_v165 h_v166 (by ns_tac) (by ns_tac) as ⟨v167, s41, hinv41, h_v167⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 h_v163 dropping h_v165 h_v166 hinv40 s40 v165 v166
  store_step with Store.apply_rep s41 v163 v167 _ _ hinv41 h64 h_v163 h_v167 (by ns_tac) (by ns_tac) as ⟨v168, s42, hinv42, h_v168⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 h_v161 dropping h_v163 h_v167 hinv41 s41 v163 v167
  store_step with Store.apply_rep s42 v161 v168 _ _ hinv42 h64 h_v161 h_v168 (by ns_tac) (by ns_tac) as ⟨v169, s43, hinv43, h_v169⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 h_v159 dropping h_v161 h_v168 hinv42 s42 v161 v168
  store_step with Store.apply_rep s43 v159 v169 _ _ hinv43 h64 h_v159 h_v169 (by ns_tac) (by ns_tac) as ⟨v170, s44, hinv44, h_v170⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 dropping h_v159 h_v169 hinv43 s43 v159 v169
  store_step with Store.apply_rep s44 v170 a1 _ _ hinv44 h64 h_v170 h_a1 (by ns_tac) (by ns_tac) as ⟨v171, s45, hinv45, h_v171⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 h_v158 dropping h_v170 hinv44 s44 v170
  step as ⟨e_v172, he_v172⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s45 e_v172 (by rw [he_v172]; rfl) h_v158 h_a0 h_v171 hinv45 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v172, s46, hinv46, h_v172⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v157 dropping h_v158 h_v171 he_v172 hinv45 e_v172 s45 v158 v171
  store_step with Store.apply_mk_rep s46 v157 v172 _ _ hinv46 h64 h_v157 h_v172 as ⟨v173, s47, hinv47, h_v173⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 dropping h_v157 h_v172 hinv46 s46 v157 v172
  step as ⟨e_v174, he_v174⟩
  store_step with CtorSpec.eo_concat.construct s47 e_v174 (by rw [he_v174]; exact empty_args) hinv47 h64 as ⟨v174, s48, hinv48, h_v174⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 dropping he_v174 hinv47 e_v174 s47
  step as ⟨e_v175, he_v175⟩
  store_step with CtorSpec.eo_bvxor.construct s48 e_v175 (by rw [he_v175]; exact empty_args) hinv48 h64 as ⟨v175, s49, hinv49, h_v175⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 dropping he_v175 hinv48 e_v175 s48
  step as ⟨e_v176, he_v176⟩
  store_step with CtorSpec.eo_extract.construct s49 e_v176 (by rw [he_v176]; rfl) h_a5 h_a6 hinv49 h64 as ⟨v176, s50, hinv50, h_v176⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 dropping he_v176 hinv49 e_v176 s49
  step as ⟨e_v177, he_v177⟩
  store_step with CtorSpec.eo_bvxor.construct s50 e_v177 (by rw [he_v177]; exact empty_args) hinv50 h64 as ⟨v177, s51, hinv51, h_v177⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 h_v176 dropping he_v177 hinv50 e_v177 s50
  step as ⟨e_v178, he_v178⟩
  store_step with CtorSpec.eo_bvxor.construct s51 e_v178 (by rw [he_v178]; exact empty_args) hinv51 h64 as ⟨v178, s52, hinv52, h_v178⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 h_v176 h_v177 dropping he_v178 hinv51 e_v178 s51
  step as ⟨e_v179, he_v179⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s52 e_v179 (by rw [he_v179]; rfl) h_v178 h_a0 h_a1 hinv52 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v179, s53, hinv53, h_v179⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 h_v176 h_v177 dropping h_v178 he_v179 hinv52 e_v179 s52 v178
  step as ⟨e_v180, he_v180⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s53 e_v180 (by rw [he_v180]; rfl) h_v177 h_v179 hinv53 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v180, s54, hinv54, h_v180⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 h_v176 dropping h_v177 h_v179 he_v180 hinv53 e_v180 s53 v177 v179
  store_step with Store.apply_mk_rep s54 v176 v180 _ _ hinv54 h64 h_v176 h_v180 as ⟨v181, s55, hinv55, h_v181⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v175 dropping h_v176 h_v180 hinv54 s54 v176 v180
  store_step with Store.apply_mk_rep s55 v175 v181 _ _ hinv55 h64 h_v175 h_v181 as ⟨v182, s56, hinv56, h_v182⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 dropping h_v175 h_v181 hinv55 s55 v175 v181
  step as ⟨e_v183, he_v183⟩
  store_step with CtorSpec.eo_bvxor.construct s56 e_v183 (by rw [he_v183]; exact empty_args) hinv56 h64 as ⟨v183, s57, hinv57, h_v183⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 dropping he_v183 hinv56 e_v183 s56
  store_step with Store.apply_rep s57 v183 a3 _ _ hinv57 h64 h_v183 h_a3 (by ns_tac) (by ns_tac) as ⟨v184, s58, hinv58, h_v184⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 dropping h_a3 h_v183 hinv57 s57 v183
  step as ⟨e_v185, he_v185⟩
  store_step with CtorSpec.eo_bvxor.construct s58 e_v185 (by rw [he_v185]; exact empty_args) hinv58 h64 as ⟨v185, s59, hinv59, h_v185⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 dropping he_v185 hinv58 e_v185 s58
  step as ⟨e_v186, he_v186⟩
  store_step with CtorSpec.eo_extract.construct s59 e_v186 (by rw [he_v186]; rfl) h_a5 h_a6 hinv59 h64 as ⟨v186, s60, hinv60, h_v186⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 dropping h_a5 h_a6 he_v186 hinv59 e_v186 s59
  step as ⟨e_v187, he_v187⟩
  store_step with CtorSpec.eo_bvxor.construct s60 e_v187 (by rw [he_v187]; exact empty_args) hinv60 h64 as ⟨v187, s61, hinv61, h_v187⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 h_v186 dropping he_v187 hinv60 e_v187 s60
  step as ⟨e_v188, he_v188⟩
  store_step with CtorSpec.eo_bvxor.construct s61 e_v188 (by rw [he_v188]; exact empty_args) hinv61 h64 as ⟨v188, s62, hinv62, h_v188⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 h_v186 h_v187 dropping he_v188 hinv61 e_v188 s61
  step as ⟨e_v189, he_v189⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s62 e_v189 (by rw [he_v189]; rfl) h_v188 h_a0 h_a1 hinv62 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v189, s63, hinv63, h_v189⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 h_v186 h_v187 dropping h_v188 he_v189 hinv62 e_v189 s62 v188
  step as ⟨e_v190, he_v190⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s63 e_v190 (by rw [he_v190]; rfl) h_v187 h_v189 hinv63 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v190, s64, hinv64, h_v190⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 h_v186 dropping h_v187 h_v189 he_v190 hinv63 e_v190 s63 v187 v189
  store_step with Store.apply_mk_rep s64 v186 v190 _ _ hinv64 h64 h_v186 h_v190 as ⟨v191, s65, hinv65, h_v191⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 dropping h_v186 h_v190 hinv64 s64 v186 v190
  store_step with ih.eo__24eo_5ftypeof s65 v191 _ hinv65 h64 (hG.rem hrem) h_v191 as ⟨v192, s66, hinv66, h_v192⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 h_v185 dropping h_v191 hinv65 s65 v191
  store_step with ih.eo__24eo_5fnil s66 v185 v192 _ _ hinv66 h64 (hG.rem hrem) h_v185 h_v192 as ⟨v193, s67, hinv67, h_v193⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 h_v184 dropping h_v185 h_v192 hinv66 s66 v185 v192
  store_step with Store.apply_mk_rep s67 v184 v193 _ _ hinv67 h64 h_v184 h_v193 as ⟨v194, s68, hinv68, h_v194⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 h_v182 dropping h_v184 h_v193 hinv67 s67 v184 v193
  store_step with Store.apply_mk_rep s68 v182 v194 _ _ hinv68 h64 h_v182 h_v194 as ⟨v195, s69, hinv69, h_v195⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v174 dropping h_v182 h_v194 hinv68 s68 v182 v194
  store_step with Store.apply_mk_rep s69 v174 v195 _ _ hinv69 h64 h_v174 h_v195 as ⟨v196, s70, hinv70, h_v196⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 dropping h_v174 h_v195 hinv69 s69 v174 v195
  step as ⟨e_v197, he_v197⟩
  store_step with CtorSpec.eo_concat.construct s70 e_v197 (by rw [he_v197]; exact empty_args) hinv70 h64 as ⟨v197, s71, hinv71, h_v197⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 dropping he_v197 hinv70 e_v197 s70
  step as ⟨e_v198, he_v198⟩
  store_step with CtorSpec.eo_bvxor.construct s71 e_v198 (by rw [he_v198]; exact empty_args) hinv71 h64 as ⟨v198, s72, hinv72, h_v198⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 dropping he_v198 hinv71 e_v198 s71
  step as ⟨e_v199, he_v199⟩
  store_step with CtorSpec.eo_extract.construct s72 e_v199 (by rw [he_v199]; rfl) h_a7 h_a8 hinv72 h64 as ⟨v199, s73, hinv73, h_v199⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 dropping he_v199 hinv72 e_v199 s72
  step as ⟨e_v200, he_v200⟩
  store_step with CtorSpec.eo_bvxor.construct s73 e_v200 (by rw [he_v200]; exact empty_args) hinv73 h64 as ⟨v200, s74, hinv74, h_v200⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 h_v199 dropping he_v200 hinv73 e_v200 s73
  step as ⟨e_v201, he_v201⟩
  store_step with CtorSpec.eo_bvxor.construct s74 e_v201 (by rw [he_v201]; exact empty_args) hinv74 h64 as ⟨v201, s75, hinv75, h_v201⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 h_v199 h_v200 dropping he_v201 hinv74 e_v201 s74
  step as ⟨e_v202, he_v202⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s75 e_v202 (by rw [he_v202]; rfl) h_v201 h_a0 h_a1 hinv75 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v202, s76, hinv76, h_v202⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 h_v199 h_v200 dropping h_v201 he_v202 hinv75 e_v202 s75 v201
  step as ⟨e_v203, he_v203⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s76 e_v203 (by rw [he_v203]; rfl) h_v200 h_v202 hinv76 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v203, s77, hinv77, h_v203⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 h_v199 dropping h_v200 h_v202 he_v203 hinv76 e_v203 s76 v200 v202
  store_step with Store.apply_mk_rep s77 v199 v203 _ _ hinv77 h64 h_v199 h_v203 as ⟨v204, s78, hinv78, h_v204⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v198 dropping h_v199 h_v203 hinv77 s77 v199 v203
  store_step with Store.apply_mk_rep s78 v198 v204 _ _ hinv78 h64 h_v198 h_v204 as ⟨v205, s79, hinv79, h_v205⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 dropping h_v198 h_v204 hinv78 s78 v198 v204
  step as ⟨e_v206, he_v206⟩
  store_step with CtorSpec.eo_bvxor.construct s79 e_v206 (by rw [he_v206]; exact empty_args) hinv79 h64 as ⟨v206, s80, hinv80, h_v206⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v205 dropping he_v206 hinv79 e_v206 s79
  store_step with Store.apply_rep s80 v206 a2 _ _ hinv80 h64 h_v206 h_a2 (by ns_tac) (by ns_tac) as ⟨v207, s81, hinv81, h_v207⟩ growing hG carrying h_a0 h_a1 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v205 dropping h_a2 h_v206 hinv80 s80 v206
  step as ⟨e_v208, he_v208⟩
  store_step with CtorSpec.eo_bvxor.construct s81 e_v208 (by rw [he_v208]; exact empty_args) hinv81 h64 as ⟨v208, s82, hinv82, h_v208⟩ growing hG carrying h_a0 h_a1 h_a4 h_a7 h_a8 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 dropping he_v208 hinv81 e_v208 s81
  step as ⟨e_v209, he_v209⟩
  store_step with CtorSpec.eo_extract.construct s82 e_v209 (by rw [he_v209]; rfl) h_a7 h_a8 hinv82 h64 as ⟨v209, s83, hinv83, h_v209⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 dropping h_a7 h_a8 he_v209 hinv82 e_v209 s82
  step as ⟨e_v210, he_v210⟩
  store_step with CtorSpec.eo_bvxor.construct s83 e_v210 (by rw [he_v210]; exact empty_args) hinv83 h64 as ⟨v210, s84, hinv84, h_v210⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 h_v209 dropping he_v210 hinv83 e_v210 s83
  step as ⟨e_v211, he_v211⟩
  store_step with CtorSpec.eo_bvxor.construct s84 e_v211 (by rw [he_v211]; exact empty_args) hinv84 h64 as ⟨v211, s85, hinv85, h_v211⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 h_v209 h_v210 dropping he_v211 hinv84 e_v211 s84
  step as ⟨e_v212, he_v212⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s85 e_v212 (by rw [he_v212]; rfl) h_v211 h_a0 h_a1 hinv85 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v212, s86, hinv86, h_v212⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 h_v209 h_v210 dropping h_v211 he_v212 hinv85 e_v212 s85 v211
  step as ⟨e_v213, he_v213⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s86 e_v213 (by rw [he_v213]; rfl) h_v210 h_v212 hinv86 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v213, s87, hinv87, h_v213⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 h_v209 dropping h_v210 h_v212 he_v213 hinv86 e_v213 s86 v210 v212
  store_step with Store.apply_mk_rep s87 v209 v213 _ _ hinv87 h64 h_v209 h_v213 as ⟨v214, s88, hinv88, h_v214⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 dropping h_v209 h_v213 hinv87 s87 v209 v213
  store_step with ih.eo__24eo_5ftypeof s88 v214 _ hinv88 h64 (hG.rem hrem) h_v214 as ⟨v215, s89, hinv89, h_v215⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 h_v208 dropping h_v214 hinv88 s88 v214
  store_step with ih.eo__24eo_5fnil s89 v208 v215 _ _ hinv89 h64 (hG.rem hrem) h_v208 h_v215 as ⟨v216, s90, hinv90, h_v216⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 h_v207 dropping h_v208 h_v215 hinv89 s89 v208 v215
  store_step with Store.apply_mk_rep s90 v207 v216 _ _ hinv90 h64 h_v207 h_v216 as ⟨v217, s91, hinv91, h_v217⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 h_v205 dropping h_v207 h_v216 hinv90 s90 v207 v216
  store_step with Store.apply_mk_rep s91 v205 v217 _ _ hinv91 h64 h_v205 h_v217 as ⟨v218, s92, hinv92, h_v218⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v197 dropping h_v205 h_v217 hinv91 s91 v205 v217
  store_step with Store.apply_mk_rep s92 v197 v218 _ _ hinv92 h64 h_v197 h_v218 as ⟨v219, s93, hinv93, h_v219⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 dropping h_v197 h_v218 hinv92 s92 v197 v218
  step as ⟨e_v220, he_v220⟩
  store_step with CtorSpec.eo_concat.construct s93 e_v220 (by rw [he_v220]; exact empty_args) hinv93 h64 as ⟨v220, s94, hinv94, h_v220⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 dropping he_v220 hinv93 e_v220 s93
  step as ⟨e_v221, he_v221⟩
  store_step with CtorSpec.eo_bvxor.construct s94 e_v221 (by rw [he_v221]; exact empty_args) hinv94 h64 as ⟨v221, s95, hinv95, h_v221⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 dropping he_v221 hinv94 e_v221 s94
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s95 0#u32 (0) (by scalar_tac) hinv95 h64 as ⟨v222, s96, hinv96, h_v222⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 dropping hinv95 s95
  step as ⟨e_v223, he_v223⟩
  store_step with CtorSpec.eo_extract.construct s96 e_v223 (by rw [he_v223]; rfl) h_a9 h_v222 hinv96 h64 as ⟨v223, s97, hinv97, h_v223⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 dropping h_v222 he_v223 hinv96 e_v223 s96 v222
  step as ⟨e_v224, he_v224⟩
  store_step with CtorSpec.eo_bvxor.construct s97 e_v224 (by rw [he_v224]; exact empty_args) hinv97 h64 as ⟨v224, s98, hinv98, h_v224⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 h_v223 dropping he_v224 hinv97 e_v224 s97
  step as ⟨e_v225, he_v225⟩
  store_step with CtorSpec.eo_bvxor.construct s98 e_v225 (by rw [he_v225]; exact empty_args) hinv98 h64 as ⟨v225, s99, hinv99, h_v225⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 h_v223 h_v224 dropping he_v225 hinv98 e_v225 s98
  step as ⟨e_v226, he_v226⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s99 e_v226 (by rw [he_v226]; rfl) h_v225 h_a0 h_a1 hinv99 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v226, s100, hinv100, h_v226⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 h_v223 h_v224 dropping h_v225 he_v226 hinv99 e_v226 s99 v225
  step as ⟨e_v227, he_v227⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s100 e_v227 (by rw [he_v227]; rfl) h_v224 h_v226 hinv100 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v227, s101, hinv101, h_v227⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 h_v223 dropping h_v224 h_v226 he_v227 hinv100 e_v227 s100 v224 v226
  store_step with Store.apply_mk_rep s101 v223 v227 _ _ hinv101 h64 h_v223 h_v227 as ⟨v228, s102, hinv102, h_v228⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v221 dropping h_v223 h_v227 hinv101 s101 v223 v227
  store_step with Store.apply_mk_rep s102 v221 v228 _ _ hinv102 h64 h_v221 h_v228 as ⟨v229, s103, hinv103, h_v229⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 dropping h_v221 h_v228 hinv102 s102 v221 v228
  step as ⟨e_v230, he_v230⟩
  store_step with CtorSpec.eo_bvxor.construct s103 e_v230 (by rw [he_v230]; exact empty_args) hinv103 h64 as ⟨v230, s104, hinv104, h_v230⟩ growing hG carrying h_a0 h_a1 h_a4 h_a9 h_v173 h_v196 h_v219 h_v220 h_v229 dropping he_v230 hinv103 e_v230 s103
  store_step with Store.apply_rep s104 v230 a4 _ _ hinv104 h64 h_v230 h_a4 (by ns_tac) (by ns_tac) as ⟨v231, s105, hinv105, h_v231⟩ growing hG carrying h_a0 h_a1 h_a9 h_v173 h_v196 h_v219 h_v220 h_v229 dropping h_a4 h_v230 hinv104 s104 v230
  step as ⟨e_v232, he_v232⟩
  store_step with CtorSpec.eo_bvxor.construct s105 e_v232 (by rw [he_v232]; exact empty_args) hinv105 h64 as ⟨v232, s106, hinv106, h_v232⟩ growing hG carrying h_a0 h_a1 h_a9 h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 dropping he_v232 hinv105 e_v232 s105
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s106 0#u32 (0) (by scalar_tac) hinv106 h64 as ⟨v233, s107, hinv107, h_v233⟩ growing hG carrying h_a0 h_a1 h_a9 h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 dropping hinv106 s106
  step as ⟨e_v234, he_v234⟩
  store_step with CtorSpec.eo_extract.construct s107 e_v234 (by rw [he_v234]; rfl) h_a9 h_v233 hinv107 h64 as ⟨v234, s108, hinv108, h_v234⟩ growing hG carrying h_a0 h_a1 h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 dropping h_a9 h_v233 he_v234 hinv107 e_v234 s107 v233
  step as ⟨e_v235, he_v235⟩
  store_step with CtorSpec.eo_bvxor.construct s108 e_v235 (by rw [he_v235]; exact empty_args) hinv108 h64 as ⟨v235, s109, hinv109, h_v235⟩ growing hG carrying h_a0 h_a1 h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 h_v234 dropping he_v235 hinv108 e_v235 s108
  step as ⟨e_v236, he_v236⟩
  store_step with CtorSpec.eo_bvxor.construct s109 e_v236 (by rw [he_v236]; exact empty_args) hinv109 h64 as ⟨v236, s110, hinv110, h_v236⟩ growing hG carrying h_a0 h_a1 h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 h_v234 h_v235 dropping he_v236 hinv109 e_v236 s109
  step as ⟨e_v237, he_v237⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s110 e_v237 (by rw [he_v237]; rfl) h_v236 h_a0 h_a1 hinv110 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v237, s111, hinv111, h_v237⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 h_v234 h_v235 dropping h_a0 h_a1 h_v236 he_v237 hinv110 e_v237 s110 v236
  step as ⟨e_v238, he_v238⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s111 e_v238 (by rw [he_v238]; rfl) h_v235 h_v237 hinv111 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v238, s112, hinv112, h_v238⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 h_v234 dropping h_v235 h_v237 he_v238 hinv111 e_v238 s111 v235 v237
  store_step with Store.apply_mk_rep s112 v234 v238 _ _ hinv112 h64 h_v234 h_v238 as ⟨v239, s113, hinv113, h_v239⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 dropping h_v234 h_v238 hinv112 s112 v234 v238
  store_step with ih.eo__24eo_5ftypeof s113 v239 _ hinv113 h64 (hG.rem hrem) h_v239 as ⟨v240, s114, hinv114, h_v240⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 h_v232 dropping h_v239 hinv113 s113 v239
  store_step with ih.eo__24eo_5fnil s114 v232 v240 _ _ hinv114 h64 (hG.rem hrem) h_v232 h_v240 as ⟨v241, s115, hinv115, h_v241⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 h_v231 dropping h_v232 h_v240 hinv114 s114 v232 v240
  store_step with Store.apply_mk_rep s115 v231 v241 _ _ hinv115 h64 h_v231 h_v241 as ⟨v242, s116, hinv116, h_v242⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 h_v229 dropping h_v231 h_v241 hinv115 s115 v231 v241
  store_step with Store.apply_mk_rep s116 v229 v242 _ _ hinv116 h64 h_v229 h_v242 as ⟨v243, s117, hinv117, h_v243⟩ growing hG carrying h_v173 h_v196 h_v219 h_v220 dropping h_v229 h_v242 hinv116 s116 v229 v242
  store_step with Store.apply_mk_rep s117 v220 v243 _ _ hinv117 h64 h_v220 h_v243 as ⟨v244, s118, hinv118, h_v244⟩ growing hG carrying h_v173 h_v196 h_v219 dropping h_v220 h_v243 hinv117 s117 v220 v243
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s118 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv118 h64 as ⟨v245, s119, hinv119, h_v245⟩ growing hG carrying h_v173 h_v196 h_v219 h_v244 dropping hinv118 s118
  store_step with Store.apply_mk_rep s119 v244 v245 _ _ hinv119 h64 h_v244 h_v245 as ⟨v246, s120, hinv120, h_v246⟩ growing hG carrying h_v173 h_v196 h_v219 dropping h_v244 h_v245 hinv119 s119 v244 v245
  store_step with Store.apply_mk_rep s120 v219 v246 _ _ hinv120 h64 h_v219 h_v246 as ⟨v247, s121, hinv121, h_v247⟩ growing hG carrying h_v173 h_v196 dropping h_v219 h_v246 hinv120 s120 v219 v246
  store_step with Store.apply_mk_rep s121 v196 v247 _ _ hinv121 h64 h_v196 h_v247 as ⟨v248, s122, hinv122, h_v248⟩ growing hG carrying h_v173 dropping h_v196 h_v247 hinv121 s121 v196 v247
  store_step with Store.apply_mk_rep s122 v173 v248 _ _ hinv122 h64 h_v173 h_v248 as ⟨v249, s123, hinv123, h_v249⟩ growing hG carrying dropping h_v173 h_v248 hinv122 s122 v173 v248
  case_done hinv123 hG with h_v249 in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hn_a9 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v54 hn_v55 hn_v57 hn_v58 hn_v61 hn_v62 hn_v64 hn_v65 hn_v68 hn_v69 hn_v72 hn_v73 hn_v75 hn_v76 hn_v79 hn_v80 hn_v86 hn_v87 hn_v89 hn_v90 hn_v93 hn_v94 hn_v96 hn_v97 hn_v100 hn_v101 hn_v103 hn_v104 hn_v107 hn_v108 hn_v111 hn_v112 hn_v114 hn_v115 hn_v118 hn_v119 hn_v126 hn_v127 hn_v129 hn_v130 hn_v133 hn_v134 hn_v139 hn_v140 hn_v142 hn_v143 hn_v146 hn_v147 hn_v149 hn_v150 hn_v153 hn_v154

set_option maxHeartbeats 6000000 in
/-- logos's `__eo_prog_bv_xor_concat_pullup3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) (hw_a10 : Valid.valid x_a10) (hw_a11 : Valid.valid x_a11) (hw_a12 : Valid.valid x_a12) (hw_a13 : Valid.valid x_a13) (hw_a14 : Valid.valid x_a14) :
    __eo_prog_bv_xor_concat_pullup3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else if x_a7 = Eo.Term.Stuck then HasStuck.stuck else if x_a8 = Eo.Term.Stuck then HasStuck.stuck else if x_a9 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_concat_pullup3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_concat_pullup3
  unfold EoCases.__eo_prog_bv_xor_concat_pullup3.case_0
  logos_eq

set_option maxHeartbeats 6000000 in
theorem body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (x_a11 : _) (x_a12 : _) (x_a13 : _) (x_a14 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (h_a11 : Represents.rep s a11 x_a11) (h_a12 : Represents.rep s a12 x_a12) (h_a13 : Represents.rep s a13 x_a13) (h_a14 : Represents.rep s a14 x_a14) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3 s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9) (by valid_tac hinv h_a10) (by valid_tac hinv h_a11) (by valid_tac hinv h_a12) (by valid_tac hinv h_a13) (by valid_tac hinv h_a14)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3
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
  stuck_check h_a9 : x_a9 as hn_a9 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hn_a9
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hn_a9
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_a8 hn_a9 hc0 in EoCases.__eo_prog_bv_xor_concat_pullup3.case_0

set_option maxHeartbeats 6000000 in
theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 h_a11 h_a12 h_a13 h_a14
  unfold eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3 s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 x_a11 x_a12 x_a13 x_a14 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn) (by congr_one h_a10 hn) (by congr_one h_a11 hn) (by congr_one h_a12 hn) (by congr_one h_a13 hn) (by congr_one h_a14 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
