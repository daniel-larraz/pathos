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

set_option maxHeartbeats 2640000 in
theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a8 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v4 h_v6 h_v7 dropping h_a8 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v7 a6 with h_v7 h_a6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a9 h_a10 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v11 a2 with h_v11 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a9 as ⟨v14, x_v14, h_v14⟩ else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v14 as ⟨v16, v17, x_v16, x_v17, h_v16, h_v17, hn_v16, hn_v17⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v16 as ⟨v19, v20, x_v19, x_v20, h_v19, h_v20, hn_v19, hn_v20⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v21, s3, hinv3, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v17 h_v19 h_v20 dropping h_a9 h_v10 h_v11 h_v12 h_v14 h_v16 hinv2 s2 v10 v11 v12 v14 v16
  pat_same v19 v21 with h_v19 h_v21 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v20 a5 with h_v20 h_a5 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v17 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v23 as ⟨v26, v27, x_v26, x_v27, h_v26, h_v27, hn_v26, hn_v27⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__2d.constant s3 hinv3 h64 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v26 h_v27 dropping h_v17 h_v19 h_v20 h_v21 h_v23 hinv3 s3 v17 v19 v20 v21 v23
  pat_same v26 v28 with h_v26 h_v28 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v27 as ⟨v30, v31, x_v30, x_v31, h_v30, h_v31, hn_v30, hn_v31⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s4 hinv4 h64 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v30 h_v31 dropping h_v26 h_v27 h_v28 hinv4 s4 v26 v27 v28
  pat_same v30 v32 with h_v30 h_v32 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v34 as ⟨v37, v38, x_v37, x_v38, h_v37, h_v38, hn_v37, hn_v38⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo_concat.constant s5 hinv5 h64 as ⟨v39, s6, hinv6, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v35 h_v37 h_v38 dropping h_v30 h_v31 h_v32 h_v34 hinv5 s5 v30 v31 v32 v34
  pat_same v37 v39 with h_v37 h_v39 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v38 a3 with h_v38 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v35 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v41 as ⟨v44, v45, x_v44, x_v45, h_v44, h_v45, hn_v44, hn_v45⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v46, s7, hinv7, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 h_v42 h_v44 h_v45 dropping h_v35 h_v37 h_v38 h_v39 h_v41 hinv6 s6 v35 v37 v38 v39 v41
  pat_same v44 v46 with h_v44 h_v46 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v45 a2 with h_v45 h_a2 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v42 a4 with h_v42 h_a4 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 1#u32 (1) (by rfl) hinv7 h64 as ⟨v47, s8, hinv8, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a10 h_v24 dropping h_v42 h_v44 h_v45 h_v46 hinv7 s7 v42 v44 v45 v46
  pat_same v24 v47 with h_v24 h_v47 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a10 as ⟨v49, x_v49, h_v49⟩ else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v49 as ⟨v51, v52, x_v51, x_v52, h_v51, h_v52, hn_v51, hn_v52⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v51 as ⟨v54, v55, x_v54, x_v55, h_v54, h_v55, hn_v54, hn_v55⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v56, s9, hinv9, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v52 h_v54 h_v55 dropping h_a10 h_v24 h_v47 h_v49 h_v51 hinv8 s8 v24 v47 v49 v51
  pat_same v54 v56 with h_v54 h_v56 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v55 a7 with h_v55 h_a7 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v52 as ⟨v58, v59, x_v58, x_v59, h_v58, h_v59, hn_v58, hn_v59⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v58 as ⟨v61, v62, x_v61, x_v62, h_v61, h_v62, hn_v61, hn_v62⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__2d.constant s9 hinv9 h64 as ⟨v63, s10, hinv10, h_v63⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 h_v61 h_v62 dropping h_v52 h_v54 h_v55 h_v56 h_v58 hinv9 s9 v52 v54 v55 v56 v58
  pat_same v61 v63 with h_v61 h_v63 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_unapply h_v62 as ⟨v65, v66, x_v65, x_v66, h_v65, h_v66, hn_v65, hn_v66⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__40bvsize.constant s10 hinv10 h64 as ⟨v67, s11, hinv11, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 h_v65 h_v66 dropping h_v61 h_v62 h_v63 hinv10 s10 v61 v62 v63
  pat_same v65 v67 with h_v65 h_v67 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  pat_same v66 a2 with h_v66 h_a2 using hinv11 else hinv11 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by rfl) hinv11 h64 as ⟨v68, s12, hinv12, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v59 dropping h_v65 h_v66 h_v67 hinv11 s11 v65 v66 v67
  pat_same v59 v68 with h_v59 h_v68 using hinv12 else hinv12 hG in EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  store_step with CtorSpec.eo__3d.constant s12 hinv12 h64 as ⟨v69, s13, hinv13, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v59 h_v68 hinv12 s12 v59 v68
  store_step with CtorSpec.eo_bvxor.constant s13 hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 dropping hinv13 s13
  store_step with CtorSpec.eo_bvxor.constant s14 hinv14 h64 as ⟨v71, s15, hinv15, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping hinv14 s14
  store_step with CtorSpec.eo_concat.constant s15 hinv15 h64 as ⟨v72, s16, hinv16, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 dropping hinv15 s15
  store_step with CtorSpec.eo_concat.constant s16 hinv16 h64 as ⟨v73, s17, hinv17, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping hinv16 s16
  store_step with Store.apply_rep s17 v73 a3 _ _ hinv17 h64 h_v73 h_a3 (by ns_tac) (by ns_tac) as ⟨v74, s18, hinv18, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping h_v73 hinv17 s17 v73
  store_step with CtorSpec.eo_concat.constant s18 hinv18 h64 as ⟨v75, s19, hinv19, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping hinv18 s18
  store_step with Store.apply_rep s19 v75 a2 _ _ hinv19 h64 h_v75 h_a2 (by ns_tac) (by ns_tac) as ⟨v76, s20, hinv20, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping h_v75 hinv19 s19 v75
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s20 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv20 h64 as ⟨v77, s21, hinv21, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 h_v76 dropping hinv20 s20
  store_step with Store.apply_rep s21 v76 v77 _ _ hinv21 h64 h_v76 h_v77 (by ns_tac) (by ns_tac) as ⟨v78, s22, hinv22, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 h_v74 dropping h_v76 h_v77 hinv21 s21 v76 v77
  store_step with Store.apply_rep s22 v74 v78 _ _ hinv22 h64 h_v74 h_v78 (by ns_tac) (by ns_tac) as ⟨v79, s23, hinv23, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 h_v72 dropping h_v74 h_v78 hinv22 s22 v74 v78
  step as ⟨e_v80, he_v80⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s23 e_v80 (by rw [he_v80]; rfl) h_v72 h_a4 h_v79 hinv23 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v80, s24, hinv24, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 h_v71 dropping h_v72 h_v79 he_v80 hinv23 e_v80 s23 v72 v79
  store_step with Store.apply_mk_rep s24 v71 v80 _ _ hinv24 h64 h_v71 h_v80 as ⟨v81, s25, hinv25, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping h_v71 h_v80 hinv24 s24 v71 v80
  store_step with Store.apply_mk_rep s25 v81 a1 _ _ hinv25 h64 h_v81 h_a1 as ⟨v82, s26, hinv26, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 h_v70 dropping h_v81 hinv25 s25 v81
  step as ⟨e_v83, he_v83⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s26 e_v83 (by rw [he_v83]; rfl) h_v70 h_a0 h_v82 hinv26 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v83, s27, hinv27, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v69 dropping h_v70 h_v82 he_v83 hinv26 e_v83 s26 v70 v82
  store_step with Store.apply_mk_rep s27 v69 v83 _ _ hinv27 h64 h_v69 h_v83 as ⟨v84, s28, hinv28, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 dropping h_v69 h_v83 hinv27 s27 v69 v83
  store_step with CtorSpec.eo_concat.constant s28 hinv28 h64 as ⟨v85, s29, hinv29, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 dropping hinv28 s28
  store_step with CtorSpec.eo_bvxor.constant s29 hinv29 h64 as ⟨v86, s30, hinv30, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 dropping hinv29 s29
  step as ⟨e_v87, he_v87⟩
  store_step with CtorSpec.eo_extract.construct s30 e_v87 (by rw [he_v87]; rfl) h_a5 h_a6 hinv30 h64 as ⟨v87, s31, hinv31, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 dropping he_v87 hinv30 e_v87 s30
  store_step with CtorSpec.eo_bvxor.constant s31 hinv31 h64 as ⟨v88, s32, hinv32, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 dropping hinv31 s31
  store_step with CtorSpec.eo_bvxor.constant s32 hinv32 h64 as ⟨v89, s33, hinv33, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 h_v88 dropping hinv32 s32
  step as ⟨e_v90, he_v90⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s33 e_v90 (by rw [he_v90]; rfl) h_v89 h_a0 h_a1 hinv33 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v90, s34, hinv34, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 h_v88 dropping h_v89 he_v90 hinv33 e_v90 s33 v89
  step as ⟨e_v91, he_v91⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s34 e_v91 (by rw [he_v91]; rfl) h_v88 h_v90 hinv34 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v91, s35, hinv35, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 h_v87 dropping h_v88 h_v90 he_v91 hinv34 e_v91 s34 v88 v90
  store_step with Store.apply_mk_rep s35 v87 v91 _ _ hinv35 h64 h_v87 h_v91 as ⟨v92, s36, hinv36, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v86 dropping h_v87 h_v91 hinv35 s35 v87 v91
  store_step with Store.apply_mk_rep s36 v86 v92 _ _ hinv36 h64 h_v86 h_v92 as ⟨v93, s37, hinv37, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 dropping h_v86 h_v92 hinv36 s36 v86 v92
  store_step with CtorSpec.eo_bvxor.constant s37 hinv37 h64 as ⟨v94, s38, hinv38, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 dropping hinv37 s37
  store_step with CtorSpec.eo_concat.constant s38 hinv38 h64 as ⟨v95, s39, hinv39, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 dropping hinv38 s38
  store_step with CtorSpec.eo_concat.constant s39 hinv39 h64 as ⟨v96, s40, hinv40, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 dropping hinv39 s39
  store_step with CtorSpec.eo_concat.constant s40 hinv40 h64 as ⟨v97, s41, hinv41, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping hinv40 s40
  store_step with Store.apply_rep s41 v97 a3 _ _ hinv41 h64 h_v97 h_a3 (by ns_tac) (by ns_tac) as ⟨v98, s42, hinv42, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping h_a3 h_v97 hinv41 s41 v97
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s42 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv42 h64 as ⟨v99, s43, hinv43, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 h_v98 dropping hinv42 s42
  store_step with Store.apply_rep s43 v98 v99 _ _ hinv43 h64 h_v98 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s44, hinv44, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 h_v96 dropping h_v98 h_v99 hinv43 s43 v98 v99
  step as ⟨e_v101, he_v101⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s44 e_v101 (by rw [he_v101]; rfl) h_v96 h_a4 h_v100 hinv44 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v101, s45, hinv45, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 h_v95 dropping h_a4 h_v100 h_v96 he_v101 hinv44 e_v101 s44 v100 v96
  step as ⟨e_v102, he_v102⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s45 e_v102 (by rw [he_v102]; rfl) h_v95 h_v101 hinv45 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v102, s46, hinv46, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v94 dropping h_v101 h_v95 he_v102 hinv45 e_v102 s45 v101 v95
  store_step with Store.apply_mk_rep s46 v94 v102 _ _ hinv46 h64 h_v94 h_v102 as ⟨v103, s47, hinv47, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 dropping h_v102 h_v94 hinv46 s46 v102 v94
  store_step with CtorSpec.eo_bvxor.constant s47 hinv47 h64 as ⟨v104, s48, hinv48, h_v104⟩ growing hG carrying h_a0 h_a1 h_a2 h_a5 h_a6 h_a7 h_v84 h_v85 h_v93 h_v103 dropping hinv47 s47
  step as ⟨e_v105, he_v105⟩
  store_step with CtorSpec.eo_extract.construct s48 e_v105 (by rw [he_v105]; rfl) h_a5 h_a6 hinv48 h64 as ⟨v105, s49, hinv49, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_a5 h_a6 he_v105 hinv48 e_v105 s48
  store_step with CtorSpec.eo_bvxor.constant s49 hinv49 h64 as ⟨v106, s50, hinv50, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 dropping hinv49 s49
  store_step with CtorSpec.eo_bvxor.constant s50 hinv50 h64 as ⟨v107, s51, hinv51, h_v107⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 h_v106 dropping hinv50 s50
  step as ⟨e_v108, he_v108⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s51 e_v108 (by rw [he_v108]; rfl) h_v107 h_a0 h_a1 hinv51 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v108, s52, hinv52, h_v108⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 h_v106 dropping h_v107 he_v108 hinv51 e_v108 s51 v107
  step as ⟨e_v109, he_v109⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s52 e_v109 (by rw [he_v109]; rfl) h_v106 h_v108 hinv52 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v109, s53, hinv53, h_v109⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 h_v105 dropping h_v106 h_v108 he_v109 hinv52 e_v109 s52 v106 v108
  store_step with Store.apply_mk_rep s53 v105 v109 _ _ hinv53 h64 h_v105 h_v109 as ⟨v110, s54, hinv54, h_v110⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_v105 h_v109 hinv53 s53 v105 v109
  store_step with ih.eo__24eo_5ftypeof s54 v110 _ hinv54 h64 (hG.rem hrem) h_v110 as ⟨v111, s55, hinv55, h_v111⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 h_v104 dropping h_v110 hinv54 s54 v110
  store_step with ih.eo__24eo_5fnil s55 v104 v111 _ _ hinv55 h64 (hG.rem hrem) h_v104 h_v111 as ⟨v112, s56, hinv56, h_v112⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 h_v103 dropping h_v104 h_v111 hinv55 s55 v104 v111
  store_step with Store.apply_mk_rep s56 v103 v112 _ _ hinv56 h64 h_v103 h_v112 as ⟨v113, s57, hinv57, h_v113⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 h_v93 dropping h_v103 h_v112 hinv56 s56 v103 v112
  store_step with Store.apply_mk_rep s57 v93 v113 _ _ hinv57 h64 h_v93 h_v113 as ⟨v114, s58, hinv58, h_v114⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v85 dropping h_v113 h_v93 hinv57 s57 v113 v93
  store_step with Store.apply_mk_rep s58 v85 v114 _ _ hinv58 h64 h_v85 h_v114 as ⟨v115, s59, hinv59, h_v115⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 dropping h_v114 h_v85 hinv58 s58 v114 v85
  store_step with CtorSpec.eo_concat.constant s59 hinv59 h64 as ⟨v116, s60, hinv60, h_v116⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 dropping hinv59 s59
  store_step with CtorSpec.eo_bvxor.constant s60 hinv60 h64 as ⟨v117, s61, hinv61, h_v117⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 dropping hinv60 s60
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s61 0#u32 (0) (by rfl) hinv61 h64 as ⟨v118, s62, hinv62, h_v118⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping hinv61 s61
  step as ⟨e_v119, he_v119⟩
  store_step with CtorSpec.eo_extract.construct s62 e_v119 (by rw [he_v119]; rfl) h_a7 h_v118 hinv62 h64 as ⟨v119, s63, hinv63, h_v119⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping h_v118 he_v119 hinv62 e_v119 s62 v118
  store_step with CtorSpec.eo_bvxor.constant s63 hinv63 h64 as ⟨v120, s64, hinv64, h_v120⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 dropping hinv63 s63
  store_step with CtorSpec.eo_bvxor.constant s64 hinv64 h64 as ⟨v121, s65, hinv65, h_v121⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 h_v120 dropping hinv64 s64
  step as ⟨e_v122, he_v122⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s65 e_v122 (by rw [he_v122]; rfl) h_v121 h_a0 h_a1 hinv65 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v122, s66, hinv66, h_v122⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 h_v120 dropping h_v121 he_v122 hinv65 e_v122 s65 v121
  step as ⟨e_v123, he_v123⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s66 e_v123 (by rw [he_v123]; rfl) h_v120 h_v122 hinv66 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v123, s67, hinv67, h_v123⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 h_v119 dropping h_v120 h_v122 he_v123 hinv66 e_v123 s66 v120 v122
  store_step with Store.apply_mk_rep s67 v119 v123 _ _ hinv67 h64 h_v119 h_v123 as ⟨v124, s68, hinv68, h_v124⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v117 dropping h_v119 h_v123 hinv67 s67 v119 v123
  store_step with Store.apply_mk_rep s68 v117 v124 _ _ hinv68 h64 h_v117 h_v124 as ⟨v125, s69, hinv69, h_v125⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 dropping h_v117 h_v124 hinv68 s68 v117 v124
  store_step with CtorSpec.eo_bvxor.constant s69 hinv69 h64 as ⟨v126, s70, hinv70, h_v126⟩ growing hG carrying h_a0 h_a1 h_a2 h_a7 h_v84 h_v115 h_v116 h_v125 dropping hinv69 s69
  store_step with Store.apply_rep s70 v126 a2 _ _ hinv70 h64 h_v126 h_a2 (by ns_tac) (by ns_tac) as ⟨v127, s71, hinv71, h_v127⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 dropping h_a2 h_v126 hinv70 s70 v126
  store_step with CtorSpec.eo_bvxor.constant s71 hinv71 h64 as ⟨v128, s72, hinv72, h_v128⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 h_v127 dropping hinv71 s71
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s72 0#u32 (0) (by rfl) hinv72 h64 as ⟨v129, s73, hinv73, h_v129⟩ growing hG carrying h_a0 h_a1 h_a7 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping hinv72 s72
  step as ⟨e_v130, he_v130⟩
  store_step with CtorSpec.eo_extract.construct s73 e_v130 (by rw [he_v130]; rfl) h_a7 h_v129 hinv73 h64 as ⟨v130, s74, hinv74, h_v130⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_a7 h_v129 he_v130 hinv73 e_v130 s73 v129
  store_step with CtorSpec.eo_bvxor.constant s74 hinv74 h64 as ⟨v131, s75, hinv75, h_v131⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 dropping hinv74 s74
  store_step with CtorSpec.eo_bvxor.constant s75 hinv75 h64 as ⟨v132, s76, hinv76, h_v132⟩ growing hG carrying h_a0 h_a1 h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 h_v131 dropping hinv75 s75
  step as ⟨e_v133, he_v133⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s76 e_v133 (by rw [he_v133]; rfl) h_v132 h_a0 h_a1 hinv76 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v133, s77, hinv77, h_v133⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 h_v131 dropping h_a0 h_a1 h_v132 he_v133 hinv76 e_v133 s76 v132
  step as ⟨e_v134, he_v134⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s77 e_v134 (by rw [he_v134]; rfl) h_v131 h_v133 hinv77 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v134, s78, hinv78, h_v134⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 h_v130 dropping h_v131 h_v133 he_v134 hinv77 e_v134 s77 v131 v133
  store_step with Store.apply_mk_rep s78 v130 v134 _ _ hinv78 h64 h_v130 h_v134 as ⟨v135, s79, hinv79, h_v135⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_v130 h_v134 hinv78 s78 v130 v134
  store_step with ih.eo__24eo_5ftypeof s79 v135 _ hinv79 h64 (hG.rem hrem) h_v135 as ⟨v136, s80, hinv80, h_v136⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 h_v128 dropping h_v135 hinv79 s79 v135
  store_step with ih.eo__24eo_5fnil s80 v128 v136 _ _ hinv80 h64 (hG.rem hrem) h_v128 h_v136 as ⟨v137, s81, hinv81, h_v137⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 h_v127 dropping h_v128 h_v136 hinv80 s80 v128 v136
  store_step with Store.apply_mk_rep s81 v127 v137 _ _ hinv81 h64 h_v127 h_v137 as ⟨v138, s82, hinv82, h_v138⟩ growing hG carrying h_v84 h_v115 h_v116 h_v125 dropping h_v127 h_v137 hinv81 s81 v127 v137
  store_step with Store.apply_mk_rep s82 v125 v138 _ _ hinv82 h64 h_v125 h_v138 as ⟨v139, s83, hinv83, h_v139⟩ growing hG carrying h_v84 h_v115 h_v116 dropping h_v125 h_v138 hinv82 s82 v125 v138
  store_step with Store.apply_mk_rep s83 v116 v139 _ _ hinv83 h64 h_v116 h_v139 as ⟨v140, s84, hinv84, h_v140⟩ growing hG carrying h_v84 h_v115 dropping h_v116 h_v139 hinv83 s83 v116 v139
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s84 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv84 h64 as ⟨v141, s85, hinv85, h_v141⟩ growing hG carrying h_v84 h_v115 h_v140 dropping hinv84 s84
  store_step with Store.apply_mk_rep s85 v140 v141 _ _ hinv85 h64 h_v140 h_v141 as ⟨v142, s86, hinv86, h_v142⟩ growing hG carrying h_v84 h_v115 dropping h_v140 h_v141 hinv85 s85 v140 v141
  store_step with Store.apply_mk_rep s86 v115 v142 _ _ hinv86 h64 h_v115 h_v142 as ⟨v143, s87, hinv87, h_v143⟩ growing hG carrying h_v84 dropping h_v115 h_v142 hinv86 s86 v115 v142
  store_step with Store.apply_mk_rep s87 v84 v143 _ _ hinv87 h64 h_v84 h_v143 as ⟨v144, s88, hinv88, h_v144⟩ growing hG carrying dropping h_v143 h_v84 hinv87 s87 v143 v84
  case_done hinv88 hG with h_v144 in EoCases.__eo_prog_bv_xor_concat_pullup.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v16 hn_v17 hn_v19 hn_v20 hn_v23 hn_v24 hn_v26 hn_v27 hn_v30 hn_v31 hn_v34 hn_v35 hn_v37 hn_v38 hn_v41 hn_v42 hn_v44 hn_v45 hn_v51 hn_v52 hn_v54 hn_v55 hn_v58 hn_v59 hn_v61 hn_v62 hn_v65 hn_v66

/-- Case 0 of `$eo_prog_bv-xor-concat-pullup`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) (hn_a7 : x_a7 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7

/-- logos's `__eo_prog_bv_xor_concat_pullup` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) (hw_a8 : Valid.valid x_a8) (hw_a9 : Valid.valid x_a9) (hw_a10 : Valid.valid x_a10) :
    __eo_prog_bv_xor_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else if x_a7 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_concat_pullup.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_concat_pullup
  unfold EoCases.__eo_prog_bv_xor_concat_pullup.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (x_a8 : _) (x_a9 : _) (x_a10 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (h_a8 : Represents.rep s a8 x_a8) (h_a9 : Represents.rep s a9 x_a9) (h_a10 : Represents.rep s a10 x_a10) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7) (by valid_tac hinv h_a8) (by valid_tac hinv h_a9) (by valid_tac hinv h_a10)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  stuck_check h_a7 : x_a7 as hn_a7 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_a7 hc0 in EoCases.__eo_prog_bv_xor_concat_pullup.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_a8 h_a9 h_a10
  unfold eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_concat_pullup x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 x_a8 x_a9 x_a10 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn) (by congr_one h_a8 hn) (by congr_one h_a9 hn) (by congr_one h_a10 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_duplicate.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_duplicate.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping h_a2 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  pat_same v7 a1 with h_v7 h_a1 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  store_step with CtorSpec.eo__40bvsize.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v10 h_v11 dropping h_v4 h_v6 h_v7 h_v8 hinv1 s1 v4 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  pat_same v11 a0 with h_v11 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_duplicate.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  store_step with CtorSpec.eo_bvxor.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_v13 dropping hinv3 s3
  store_step with Store.apply_rep s4 v14 a0 _ _ hinv4 h64 h_v14 h_a0 (by ns_tac) (by ns_tac) as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_v13 dropping h_v14 hinv4 s4 v14
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_v13 h_v15 dropping hinv5 s5
  store_step with Store.apply_rep s6 v16 a0 _ _ hinv6 h64 h_v16 h_a0 (by ns_tac) (by ns_tac) as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_v13 h_v15 dropping h_v16 hinv6 s6 v16
  store_step with CtorSpec.eo_bvxor.constant s7 hinv7 h64 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_v13 h_v15 h_v17 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 a0 _ hinv8 h64 (hG.rem hrem) h_a0 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a1 h_v13 h_v15 h_v17 h_v18 dropping h_a0 hinv8 s8
  store_step with ih.eo__24eo_5fnil s9 v18 v19 _ _ hinv9 h64 (hG.rem hrem) h_v18 h_v19 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a1 h_v13 h_v15 h_v17 dropping h_v18 h_v19 hinv9 s9 v18 v19
  store_step with Store.apply_mk_rep s10 v17 v20 _ _ hinv10 h64 h_v17 h_v20 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a1 h_v13 h_v15 dropping h_v17 h_v20 hinv10 s10 v17 v20
  store_step with Store.apply_mk_rep s11 v15 v21 _ _ hinv11 h64 h_v15 h_v21 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a1 h_v13 dropping h_v15 h_v21 hinv11 s11 v15 v21
  store_step with Store.apply_mk_rep s12 v13 v22 _ _ hinv12 h64 h_v13 h_v22 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a1 dropping h_v13 h_v22 hinv12 s12 v13 v22
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s13 e_v24 (by rw [he_v24]; rfl) h_a1 hinv13 h64 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_v23 dropping h_a1 he_v24 hinv13 e_v24 s13
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_v23 h_v24 dropping hinv14 s14
  store_step with Store.apply_rep s15 v24 v25 _ _ hinv15 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_v23 dropping h_v24 h_v25 hinv15 s15 v24 v25
  store_step with Store.apply_mk_rep s16 v23 v26 _ _ hinv16 h64 h_v23 h_v26 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying dropping h_v23 h_v26 hinv16 s16 v23 v26
  case_done hinv17 hG with h_v27 in EoCases.__eo_prog_bv_xor_duplicate.case_0 using hn_a0 hn_a1 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_bv-xor-duplicate`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_duplicate.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_duplicate.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s a0 a1 a2 = case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_bv_xor_duplicate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dduplicate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_bv_xor_duplicate x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_duplicate.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_duplicate
  unfold EoCases.__eo_prog_bv_xor_duplicate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_duplicate x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dduplicate.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dduplicate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_xor_duplicate.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dduplicate.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fbv_2dxor_2dduplicate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dduplicate s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_duplicate x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dduplicate_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dnot s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_not.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_not.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dnot
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvxor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_bvnot.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_bvnot.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a1 _ _ hinv7 h64 h_v6 h_a1 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v5 dropping h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with CtorSpec.eo_bvxor.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v8 dropping hinv9 s9
  store_step with CtorSpec.eo_bvnot.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v8 h_v9 dropping hinv10 s10
  store_step with Store.apply_rep s11 v10 a0 _ _ hinv11 h64 h_v10 h_a0 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v8 h_v9 dropping h_v10 hinv11 s11 v10
  store_step with ih.eo__24eo_5ftypeof s12 v11 _ hinv12 h64 (hG.rem hrem) h_v11 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v8 h_v9 dropping h_v11 hinv12 s12 v11
  store_step with ih.eo__24eo_5fnil s13 v9 v12 _ _ hinv13 h64 (hG.rem hrem) h_v9 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 h_v8 dropping h_v12 h_v9 hinv13 s13 v12 v9
  store_step with Store.apply_mk_rep s14 v8 v13 _ _ hinv14 h64 h_v8 h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v0 h_v4 dropping h_v13 h_v8 hinv14 s14 v13 v8
  store_step with Store.apply_mk_rep s15 v4 v14 _ _ hinv15 h64 h_v4 h_v14 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v14 h_v4 hinv15 s15 v14 v4
  store_step with Store.apply_mk_rep s16 v0 v15 _ _ hinv16 h64 h_v0 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v15 hinv16 s16 v0 v15
  store_step with CtorSpec.eo_bvxor.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v16 dropping hinv17 s17
  store_step with Store.apply_rep s18 v17 a0 _ _ hinv18 h64 h_v17 h_a0 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_v16 dropping h_v17 hinv18 s18 v17
  store_step with CtorSpec.eo_bvxor.constant s19 hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_v16 h_v18 dropping hinv19 s19
  store_step with Store.apply_rep s20 v19 a1 _ _ hinv20 h64 h_v19 h_a1 (by ns_tac) (by ns_tac) as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_v16 h_v18 dropping h_a1 h_v19 hinv20 s20 v19
  store_step with CtorSpec.eo_bvxor.constant s21 hinv21 h64 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_v16 h_v18 h_v20 dropping hinv21 s21
  store_step with ih.eo__24eo_5ftypeof s22 a0 _ hinv22 h64 (hG.rem hrem) h_a0 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_v16 h_v18 h_v20 h_v21 dropping h_a0 hinv22 s22
  store_step with ih.eo__24eo_5fnil s23 v21 v22 _ _ hinv23 h64 (hG.rem hrem) h_v21 h_v22 as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_v16 h_v18 h_v20 dropping h_v21 h_v22 hinv23 s23 v21 v22
  store_step with Store.apply_mk_rep s24 v20 v23 _ _ hinv24 h64 h_v20 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_v16 h_v18 dropping h_v20 h_v23 hinv24 s24 v20 v23
  store_step with Store.apply_mk_rep s25 v18 v24 _ _ hinv25 h64 h_v18 h_v24 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_v16 dropping h_v18 h_v24 hinv25 s25 v18 v24
  store_step with Store.apply_mk_rep s26 v16 v25 _ _ hinv26 h64 h_v16 h_v25 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying dropping h_v16 h_v25 hinv26 s26 v16 v25
  case_done hinv27 hG with h_v26 in EoCases.__eo_prog_bv_xor_not.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_xor_not` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dnot.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_xor_not x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_not.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_not
  unfold EoCases.__eo_prog_bv_xor_not.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dnot_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dnot s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_not x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dnot.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dnot
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dnot_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_xor_not.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dnot_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dnot.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dxor_2dnot
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dnot s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_not x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dnot_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dones s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_ones.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_ones.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dones
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_xor_ones.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_same v7 a2 with h_v7 h_a2 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  store_step with CtorSpec.eo_int_2epow2.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  pat_same v18 a3 with h_v18 h_a3 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_xor_ones.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v11 h_v20 hinv4 s4 v11 v20
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 dropping hinv5 s5
  store_step with CtorSpec.eo_bvxor.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v21 h_v22 dropping hinv6 s6
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s7 e_v24 (by rw [he_v24]; rfl) h_a3 hinv7 h64 as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v21 h_v22 h_v23 dropping h_a3 he_v24 hinv7 e_v24 s7
  store_step with Store.apply_rep s8 v24 a2 _ _ hinv8 h64 h_v24 h_a2 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_v21 h_v22 h_v23 dropping h_a2 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v23 v25 _ _ hinv9 h64 h_v23 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_v21 h_v22 dropping h_v23 h_v25 hinv9 s9 v23 v25
  store_step with Store.apply_rep s10 v26 a1 _ _ hinv10 h64 h_v26 h_a1 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_v21 h_v22 dropping h_v26 hinv10 s10 v26
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s11 e_v28 (by rw [he_v28]; rfl) h_v22 h_a0 h_v27 hinv11 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_v21 dropping h_v22 h_v27 he_v28 hinv11 e_v28 s11 v22 v27
  store_step with Store.apply_mk_rep s12 v21 v28 _ _ hinv12 h64 h_v21 h_v28 as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 dropping h_v21 h_v28 hinv12 s12 v21 v28
  store_step with CtorSpec.eo_bvnot.constant s13 hinv13 h64 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_v29 dropping hinv13 s13
  store_step with CtorSpec.eo_bvxor.constant s14 hinv14 h64 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_v29 h_v30 dropping hinv14 s14
  store_step with CtorSpec.eo_bvxor.constant s15 hinv15 h64 as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_v29 h_v30 h_v31 dropping hinv15 s15
  step as ⟨e_v33, he_v33⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s16 e_v33 (by rw [he_v33]; rfl) h_v32 h_a0 h_a1 hinv16 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_v29 h_v30 h_v31 dropping h_a0 h_a1 h_v32 he_v33 hinv16 e_v33 s16 v32
  step as ⟨e_v34, he_v34⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s17 e_v34 (by rw [he_v34]; rfl) h_v31 h_v33 hinv17 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_v29 h_v30 dropping h_v31 h_v33 he_v34 hinv17 e_v34 s17 v31 v33
  store_step with Store.apply_mk_rep s18 v30 v34 _ _ hinv18 h64 h_v30 h_v34 as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_v29 dropping h_v30 h_v34 hinv18 s18 v30 v34
  store_step with Store.apply_mk_rep s19 v29 v35 _ _ hinv19 h64 h_v29 h_v35 as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying dropping h_v29 h_v35 hinv19 s19 v29 v35
  case_done hinv20 hG with h_v36 in EoCases.__eo_prog_bv_xor_ones.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_bv-xor-ones`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dxor_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dxor_2dones s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_ones.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_ones.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dxor_2dones s a0 a1 a2 a3 a4 = case_0_eo__24eo_5fprog_5fbv_2dxor_2dones s a0 a1 a2 a3 a4 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dxor_2dones case_0_eo__24eo_5fprog_5fbv_2dxor_2dones
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dxor_2dones_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_xor_ones` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dones.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_bv_xor_ones x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_ones.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_ones
  unfold EoCases.__eo_prog_bv_xor_ones.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dones_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dones s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_ones x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dones.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dones
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dxor_2dones_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_xor_ones.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dones_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dones.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fbv_2dxor_2dones
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dones s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_ones x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dones_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvxor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_bvxor.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a3 _ _ hinv3 h64 h_v2 h_a3 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_bvxor.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v5 a3 _ _ hinv6 h64 h_v5 h_a3 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 h_v4 dropping h_a3 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v6 a2 _ _ hinv7 h64 h_v6 h_a2 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 h_v4 dropping h_v6 hinv7 s7 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s8 e_v8 (by rw [he_v8]; rfl) h_v4 h_a1 h_v7 hinv8 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 h_v7 he_v8 hinv8 e_v8 s8 v4 v7
  store_step with Store.apply_mk_rep s9 v3 v8 _ _ hinv9 h64 h_v3 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v3 h_v8 hinv9 s9 v3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v10 (by rw [he_v10]; rfl) h_v1 h_a0 h_v9 hinv10 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v9 he_v10 hinv10 e_v10 s10 v1 v9
  store_step with Store.apply_mk_rep s11 v0 v10 _ _ hinv11 h64 h_v0 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v10 hinv11 s11 v0 v10
  store_step with CtorSpec.eo_bvxor.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 dropping hinv12 s12
  store_step with CtorSpec.eo_bvxor.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v12 dropping hinv13 s13
  store_step with CtorSpec.eo_bvxor.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v11 h_v12 h_v13 dropping hinv14 s14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s15 e_v15 (by rw [he_v15]; rfl) h_v14 h_a1 h_a2 hinv15 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_v11 h_v12 h_v13 dropping h_a1 h_a2 h_v14 he_v15 hinv15 e_v15 s15 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s16 e_v16 (by rw [he_v16]; rfl) h_v13 h_a0 h_v15 hinv16 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v11 h_v12 dropping h_a0 h_v13 h_v15 he_v16 hinv16 e_v16 s16 v13 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s17 e_v17 (by rw [he_v17]; rfl) h_v12 h_v16 hinv17 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v11 dropping h_v12 h_v16 he_v17 hinv17 e_v17 s17 v12 v16
  store_step with Store.apply_mk_rep s18 v11 v17 _ _ hinv18 h64 h_v11 h_v17 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v11 h_v17 hinv18 s18 v11 v17
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_bv_xor_simplify_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_xor_simplify_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_xor_simplify_1 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_simplify_1.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_simplify_1
  unfold EoCases.__eo_prog_bv_xor_simplify_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_simplify_1 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_xor_simplify_1.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_simplify_1 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvxor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_bvxor.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a3 _ _ hinv3 h64 h_v2 h_a3 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_bvxor.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_bvxor.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 dropping hinv5 s5
  store_step with CtorSpec.eo_bvnot.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v6 a3 _ _ hinv7 h64 h_v6 h_a3 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 h_v4 h_v5 dropping h_a3 h_v6 hinv7 s7 v6
  store_step with Store.apply_rep s8 v5 v7 _ _ hinv8 h64 h_v5 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 h_v4 dropping h_v5 h_v7 hinv8 s8 v5 v7
  store_step with Store.apply_rep s9 v8 a2 _ _ hinv9 h64 h_v8 h_a2 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 h_v4 dropping h_v8 hinv9 s9 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v10 (by rw [he_v10]; rfl) h_v4 h_a1 h_v9 hinv10 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v3 dropping h_v4 h_v9 he_v10 hinv10 e_v10 s10 v4 v9
  store_step with Store.apply_mk_rep s11 v3 v10 _ _ hinv11 h64 h_v3 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v10 h_v3 hinv11 s11 v10 v3
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v12 (by rw [he_v12]; rfl) h_v1 h_a0 h_v11 hinv12 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v11 he_v12 hinv12 e_v12 s12 v1 v11
  store_step with Store.apply_mk_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_bvnot.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_bvxor.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_bvxor.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_bvxor.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s18 e_v18 (by rw [he_v18]; rfl) h_v17 h_a1 h_a2 hinv18 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_a2 h_v17 he_v18 hinv18 e_v18 s18 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s19 e_v19 (by rw [he_v19]; rfl) h_v16 h_a0 h_v18 hinv19 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v13 h_v14 h_v15 dropping h_a0 h_v16 h_v18 he_v19 hinv19 e_v19 s19 v16 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v15 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v13 h_v14 dropping h_v15 h_v19 he_v20 hinv20 e_v20 s20 v15 v19
  store_step with Store.apply_mk_rep s21 v14 v20 _ _ hinv21 h64 h_v14 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v13 dropping h_v14 h_v20 hinv21 s21 v14 v20
  store_step with Store.apply_mk_rep s22 v13 v21 _ _ hinv22 h64 h_v13 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying dropping h_v13 h_v21 hinv22 s22 v13 v21
  case_done hinv23 hG with h_v22 in EoCases.__eo_prog_bv_xor_simplify_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_xor_simplify_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_xor_simplify_2 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_simplify_2.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_simplify_2
  unfold EoCases.__eo_prog_bv_xor_simplify_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_simplify_2 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_xor_simplify_2.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_simplify_2 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_xor_simplify_3.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_xor_simplify_3.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_bvxor.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_bvxor.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_bvnot.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a3 _ _ hinv4 h64 h_v3 h_a3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v2 v4 _ _ hinv5 h64 h_v2 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 h_v4 hinv5 s5 v2 v4
  store_step with CtorSpec.eo_bvxor.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v5 dropping hinv6 s6
  store_step with CtorSpec.eo_bvxor.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v5 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v7 a3 _ _ hinv8 h64 h_v7 h_a3 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v5 h_v6 dropping h_a3 h_v7 hinv8 s8 v7
  store_step with Store.apply_rep s9 v8 a2 _ _ hinv9 h64 h_v8 h_a2 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v5 h_v6 dropping h_v8 hinv9 s9 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s10 e_v10 (by rw [he_v10]; rfl) h_v6 h_a1 h_v9 hinv10 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v5 dropping h_v6 h_v9 he_v10 hinv10 e_v10 s10 v6 v9
  store_step with Store.apply_mk_rep s11 v5 v10 _ _ hinv11 h64 h_v5 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping h_v10 h_v5 hinv11 s11 v10 v5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s12 e_v12 (by rw [he_v12]; rfl) h_v1 h_a0 h_v11 hinv12 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 h_v11 he_v12 hinv12 e_v12 s12 v1 v11
  store_step with Store.apply_mk_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_bvnot.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_bvxor.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_bvxor.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with CtorSpec.eo_bvxor.constant s17 hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v13 h_v14 h_v15 h_v16 dropping hinv17 s17
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s18 e_v18 (by rw [he_v18]; rfl) h_v17 h_a1 h_a2 hinv18 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_v13 h_v14 h_v15 h_v16 dropping h_a1 h_a2 h_v17 he_v18 hinv18 e_v18 s18 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s19 e_v19 (by rw [he_v19]; rfl) h_v16 h_a0 h_v18 hinv19 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_v13 h_v14 h_v15 dropping h_a0 h_v16 h_v18 he_v19 hinv19 e_v19 s19 v16 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s20 e_v20 (by rw [he_v20]; rfl) h_v15 h_v19 hinv20 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_v13 h_v14 dropping h_v15 h_v19 he_v20 hinv20 e_v20 s20 v15 v19
  store_step with Store.apply_mk_rep s21 v14 v20 _ _ hinv21 h64 h_v14 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_v13 dropping h_v14 h_v20 hinv21 s21 v14 v20
  store_step with Store.apply_mk_rep s22 v13 v21 _ _ hinv22 h64 h_v13 h_v21 as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying dropping h_v13 h_v21 hinv22 s22 v13 v21
  case_done hinv23 hG with h_v22 in EoCases.__eo_prog_bv_xor_simplify_3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_bv_xor_simplify_3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_bv_xor_simplify_3 x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_xor_simplify_3.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_xor_simplify_3
  unfold EoCases.__eo_prog_bv_xor_simplify_3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3 s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_xor_simplify_3 x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_bv_xor_simplify_3.case_0

theorem eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3 s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_bv_xor_simplify_3 x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dxor_2dsimplify_2d3_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_eliminate.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_eliminate.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  step as ⟨e_v1, he_v1⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s1 e_v1 (by rw [he_v1]; rfl) h_a1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping he_v1 hinv1 e_v1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v0 v2 _ _ hinv3 h64 h_v0 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v2 hinv3 s3 v0 v2
  store_step with CtorSpec.eo_concat.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s5 e_v5 (by rw [he_v5]; rfl) h_a1 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_a1 he_v5 hinv5 e_v5 s5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_v3 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_v3 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with CtorSpec.eo_concat.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_v3 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v3 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s11 0#u32 0#u32 (0) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v3 h_v8 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v10 v11 _ _ hinv12 h64 h_v10 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v3 h_v8 dropping h_v10 h_v11 hinv12 s12 v10 v11
  store_step with Store.apply_rep s13 v8 v12 _ _ hinv13 h64 h_v8 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_v3 dropping h_v12 h_v8 hinv13 s13 v12 v8
  store_step with Store.apply_rep s14 v3 v13 _ _ hinv14 h64 h_v3 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_v13 h_v3 hinv14 s14 v13 v3
  case_done hinv15 hG with h_v14 in EoCases.__eo_prog_bv_zero_extend_eliminate.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_zero_extend_eliminate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_zero_extend_eliminate x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_zero_extend_eliminate.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_zero_extend_eliminate
  unfold EoCases.__eo_prog_bv_zero_extend_eliminate.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_zero_extend_eliminate x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_zero_extend_eliminate.case_0

theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_zero_extend_eliminate x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s2 e_v2 (by rw [he_v2]; rfl) h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v0 v3 _ _ hinv4 h64 h_v0 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 dropping h_v0 h_v3 hinv4 s4 v0 v3
  store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_a0 h_v4 hinv5 s5 v4
  case_done hinv6 hG with h_v5 in EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0 using hn_a0

/-- logos's `__eo_prog_bv_zero_extend_eliminate_0` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_zero_extend_eliminate_0 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_zero_extend_eliminate_0
  unfold EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_zero_extend_eliminate_0 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_zero_extend_eliminate_0.case_0

theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_zero_extend_eliminate_0 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2deliminate_2d0_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_same v7 a4 with h_v7 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v25 h_v27 h_v28 dropping h_a6 h_v11 h_v20 h_v22 h_v24 hinv4 s4 v11 v20 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v31 as ⟨v34, x_v34, h_v34⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  obtain hn_v34 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv5 h_v31
  pat_same v34 a3 with h_v34 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_same v32 a2 with h_v32 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v25 as ⟨v36, v37, x_v36, x_v37, h_v36, h_v37, hn_v36, hn_v37⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_destruct CtorSpec.eo_zero_5fextend.destruct h_v36 as ⟨v39, x_v39, h_v39⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  obtain hn_v39 := CtorSpec.eo_zero_5fextend.fields_ne_stuck hinv5 h_v36
  pat_same v39 a1 with h_v39 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v37 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_destruct CtorSpec.eo_extract.destruct h_v41 as ⟨v44, x_v44, h_v44⟩ ⟨v45, x_v45, h_v45⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  obtain ⟨hn_v44, hn_v45⟩ := CtorSpec.eo_extract.fields_ne_stuck hinv5 h_v41
  pat_same v44 a4 with h_v44 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v46, s6, hinv6, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 h_v45 dropping h_v25 h_v27 h_v28 h_v29 h_v31 h_v32 h_v34 h_v36 h_v37 h_v39 h_v41 h_v44 hinv5 s5 v25 v27 v28 v29 v31 v32 v34 v36 v37 v39 v41 v44
  pat_same v45 v46 with h_v45 h_v46 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_unapply h_v42 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v48 as ⟨v51, x_v51, h_v51⟩ else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  obtain hn_v51 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv6 h_v48
  pat_same v51 a3 with h_v51 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  pat_same v49 a2 with h_v49 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v52, s7, hinv7, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v42 h_v45 h_v46 h_v48 h_v49 h_v51 hinv6 s6 v42 v45 v46 v48 v49 v51
  store_step with CtorSpec.eo_bvult.constant s7 hinv7 h64 as ⟨v53, s8, hinv8, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v52 dropping hinv7 s7
  step as ⟨e_v54, he_v54⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s8 e_v54 (by rw [he_v54]; rfl) h_a1 hinv8 h64 as ⟨v54, s9, hinv9, h_v54⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v53 dropping h_a1 he_v54 hinv8 e_v54 s8
  store_step with Store.apply_rep s9 v54 a0 _ _ hinv9 h64 h_v54 h_a0 (by ns_tac) (by ns_tac) as ⟨v55, s10, hinv10, h_v55⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v53 dropping h_v54 hinv9 s9 v54
  store_step with Store.apply_rep s10 v53 v55 _ _ hinv10 h64 h_v53 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s11, hinv11, h_v56⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 dropping h_v53 h_v55 hinv10 s10 v53 v55
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s11 e_v57 (by rw [he_v57]; rfl) h_a3 hinv11 h64 as ⟨v57, s12, hinv12, h_v57⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v56 dropping he_v57 hinv11 e_v57 s11
  store_step with Store.apply_rep s12 v57 a2 _ _ hinv12 h64 h_v57 h_a2 (by ns_tac) (by ns_tac) as ⟨v58, s13, hinv13, h_v58⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v56 dropping h_v57 hinv12 s12 v57
  store_step with Store.apply_rep s13 v56 v58 _ _ hinv13 h64 h_v56 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s14, hinv14, h_v59⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 dropping h_v56 h_v58 hinv13 s13 v56 v58
  store_step with Store.apply_rep s14 v52 v59 _ _ hinv14 h64 h_v52 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s15, hinv15, h_v60⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 dropping h_v52 h_v59 hinv14 s14 v52 v59
  store_step with CtorSpec.eo_bvult.constant s15 hinv15 h64 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v60 dropping hinv15 s15
  store_step with Store.apply_rep s16 v61 a0 _ _ hinv16 h64 h_v61 h_a0 (by ns_tac) (by ns_tac) as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_a2 h_a3 h_a4 h_v60 dropping h_a0 h_v61 hinv16 s16 v61
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by rfl) hinv17 h64 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_a2 h_a3 h_a4 h_v60 h_v62 dropping hinv17 s17
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo_extract.construct s18 e_v64 (by rw [he_v64]; rfl) h_a4 h_v63 hinv18 h64 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_a2 h_a3 h_v60 h_v62 dropping h_a4 h_v63 he_v64 hinv18 e_v64 s18 v63
  step as ⟨e_v65, he_v65⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s19 e_v65 (by rw [he_v65]; rfl) h_a3 hinv19 h64 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_a2 h_v60 h_v62 h_v64 dropping h_a3 he_v65 hinv19 e_v65 s19
  store_step with Store.apply_rep s20 v65 a2 _ _ hinv20 h64 h_v65 h_a2 (by ns_tac) (by ns_tac) as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v60 h_v62 h_v64 dropping h_a2 h_v65 hinv20 s20 v65
  store_step with Store.apply_rep s21 v64 v66 _ _ hinv21 h64 h_v64 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v60 h_v62 dropping h_v64 h_v66 hinv21 s21 v64 v66
  store_step with Store.apply_rep s22 v62 v67 _ _ hinv22 h64 h_v62 h_v67 (by ns_tac) (by ns_tac) as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v60 dropping h_v62 h_v67 hinv22 s22 v62 v67
  store_step with Store.apply_rep s23 v60 v68 _ _ hinv23 h64 h_v60 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying dropping h_v60 h_v68 hinv23 s23 v60 v68
  case_done hinv24 hG with h_v69 in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v36 hn_v37 hn_v39 hn_v41 hn_v42 hn_v44 hn_v45 hn_v48 hn_v49 hn_v51

/-- Case 0 of `$eo_prog_bv-zero-extend-ult-const-1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s a0 a1 a2 a3 a4 a5 a6 = case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s a0 a1 a2 a3 a4 a5 a6 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_zero_extend_ult_const_1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_bv_zero_extend_ult_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_zero_extend_ult_const_1
  unfold EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_zero_extend_ult_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_zero_extend_ult_const_1.case_0

theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_bv_zero_extend_ult_const_1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_same v7 a4 with h_v7 h_a4 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v4 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  store_step with CtorSpec.eo__2d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 h_v13 h_v14 dropping h_v10 h_v4 h_v6 h_v7 h_v8 hinv1 s1 v10 v4 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  store_step with CtorSpec.eo__40bvsize.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 h_v17 h_v18 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v11 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v11 v20 with h_v11 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v22, x_v22, h_v22⟩ else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v29, s5, hinv5, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v25 h_v27 h_v28 dropping h_a6 h_v11 h_v20 h_v22 h_v24 hinv4 s4 v11 v20 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v31 as ⟨v34, x_v34, h_v34⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  obtain hn_v34 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv5 h_v31
  pat_same v34 a3 with h_v34 h_a3 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_same v32 a2 with h_v32 h_a2 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v25 as ⟨v36, v37, x_v36, x_v37, h_v36, h_v37, hn_v36, hn_v37⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_destruct CtorSpec.eo_zero_5fextend.destruct h_v36 as ⟨v39, x_v39, h_v39⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  obtain hn_v39 := CtorSpec.eo_zero_5fextend.fields_ne_stuck hinv5 h_v36
  pat_same v39 a1 with h_v39 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v37 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_destruct CtorSpec.eo_extract.destruct h_v41 as ⟨v44, x_v44, h_v44⟩ ⟨v45, x_v45, h_v45⟩ else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  obtain ⟨hn_v44, hn_v45⟩ := CtorSpec.eo_extract.fields_ne_stuck hinv5 h_v41
  pat_same v44 a4 with h_v44 h_a4 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v46, s6, hinv6, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v42 h_v45 dropping h_v25 h_v27 h_v28 h_v29 h_v31 h_v32 h_v34 h_v36 h_v37 h_v39 h_v41 h_v44 hinv5 s5 v25 v27 v28 v29 v31 v32 v34 v36 v37 v39 v41 v44
  pat_same v45 v46 with h_v45 h_v46 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_unapply h_v42 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v48 as ⟨v51, x_v51, h_v51⟩ else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  obtain hn_v51 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv6 h_v48
  pat_same v51 a3 with h_v51 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  pat_same v49 a2 with h_v49 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v52, s7, hinv7, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v42 h_v45 h_v46 h_v48 h_v49 h_v51 hinv6 s6 v42 v45 v46 v48 v49 v51
  store_step with CtorSpec.eo_bvult.constant s7 hinv7 h64 as ⟨v53, s8, hinv8, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v52 dropping hinv7 s7
  step as ⟨e_v54, he_v54⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s8 e_v54 (by rw [he_v54]; rfl) h_a3 hinv8 h64 as ⟨v54, s9, hinv9, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v52 h_v53 dropping he_v54 hinv8 e_v54 s8
  store_step with Store.apply_rep s9 v54 a2 _ _ hinv9 h64 h_v54 h_a2 (by ns_tac) (by ns_tac) as ⟨v55, s10, hinv10, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v52 h_v53 dropping h_v54 hinv9 s9 v54
  store_step with Store.apply_rep s10 v53 v55 _ _ hinv10 h64 h_v53 h_v55 (by ns_tac) (by ns_tac) as ⟨v56, s11, hinv11, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v52 dropping h_v53 h_v55 hinv10 s10 v53 v55
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo_zero_5fextend.construct s11 e_v57 (by rw [he_v57]; rfl) h_a1 hinv11 h64 as ⟨v57, s12, hinv12, h_v57⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v56 dropping h_a1 he_v57 hinv11 e_v57 s11
  store_step with Store.apply_rep s12 v57 a0 _ _ hinv12 h64 h_v57 h_a0 (by ns_tac) (by ns_tac) as ⟨v58, s13, hinv13, h_v58⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 h_v56 dropping h_v57 hinv12 s12 v57
  store_step with Store.apply_rep s13 v56 v58 _ _ hinv13 h64 h_v56 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s14, hinv14, h_v59⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v52 dropping h_v56 h_v58 hinv13 s13 v56 v58
  store_step with Store.apply_rep s14 v52 v59 _ _ hinv14 h64 h_v52 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s15, hinv15, h_v60⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 dropping h_v52 h_v59 hinv14 s14 v52 v59
  store_step with CtorSpec.eo_bvult.constant s15 hinv15 h64 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v60 dropping hinv15 s15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v60 h_v61 dropping hinv16 s16
  step as ⟨e_v63, he_v63⟩
  store_step with CtorSpec.eo_extract.construct s17 e_v63 (by rw [he_v63]; rfl) h_a4 h_v62 hinv17 h64 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_a0 h_a2 h_a3 h_v60 h_v61 dropping h_a4 h_v62 he_v63 hinv17 e_v63 s17 v62
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s18 e_v64 (by rw [he_v64]; rfl) h_a3 hinv18 h64 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_a0 h_a2 h_v60 h_v61 h_v63 dropping h_a3 he_v64 hinv18 e_v64 s18
  store_step with Store.apply_rep s19 v64 a2 _ _ hinv19 h64 h_v64 h_a2 (by ns_tac) (by ns_tac) as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_a0 h_v60 h_v61 h_v63 dropping h_a2 h_v64 hinv19 s19 v64
  store_step with Store.apply_rep s20 v63 v65 _ _ hinv20 h64 h_v63 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_a0 h_v60 h_v61 dropping h_v63 h_v65 hinv20 s20 v63 v65
  store_step with Store.apply_rep s21 v61 v66 _ _ hinv21 h64 h_v61 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_a0 h_v60 dropping h_v61 h_v66 hinv21 s21 v61 v66
  store_step with Store.apply_rep s22 v67 a0 _ _ hinv22 h64 h_v67 h_a0 (by ns_tac) (by ns_tac) as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v60 dropping h_a0 h_v67 hinv22 s22 v67
  store_step with Store.apply_rep s23 v60 v68 _ _ hinv23 h64 h_v60 h_v68 (by ns_tac) (by ns_tac) as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying dropping h_v60 h_v68 hinv23 s23 v60 v68
  case_done hinv24 hG with h_v69 in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v36 hn_v37 hn_v39 hn_v41 hn_v42 hn_v44 hn_v45 hn_v48 hn_v49 hn_v51

/-- Case 0 of `$eo_prog_bv-zero-extend-ult-const-2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 = case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 from by
    unfold try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_bv_zero_extend_ult_const_2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) :
    __eo_prog_bv_zero_extend_ult_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_zero_extend_ult_const_2
  unfold EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) :
    body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s a0 a1 a2 a3 a4 a5 a6 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_zero_extend_ult_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6)]
  unfold body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec n ih s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_bv_zero_extend_ult_const_2.case_0

theorem eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  unfold eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s1 a0 a1 a2 a3 a4 a5 a6) (fun s' t => Represents.rep s' t (__eo_prog_bv_zero_extend_ult_const_2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_2dzero_2dule_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_2dzero_2dule s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_zero_ule.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_zero_ule.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_2dzero_2dule
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_bvule.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo_int_5fto_5fbv.construct s2 e_v2 (by rw [he_v2]; rfl) h_a1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_a1 he_v2 hinv2 e_v2 s2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 h_v1 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v1 v4 _ _ hinv5 h64 h_v1 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 dropping h_v1 h_v4 hinv5 s5 v1 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 dropping h_a0 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v0 v6 _ _ hinv7 h64 h_v0 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v0 h_v6 hinv7 s7 v0 v6
  store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv9 s9 v7 v8
  case_done hinv10 hG with h_v9 in EoCases.__eo_prog_bv_zero_ule.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_bv_zero_ule` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_2dzero_2dule.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_zero_ule x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_zero_ule.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_zero_ule
  unfold EoCases.__eo_prog_bv_zero_ule.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_2dzero_2dule_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_2dzero_2dule s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_zero_ule x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_2dzero_2dule.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_2dzero_2dule
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fbv_2dzero_2dule_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_bv_zero_ule.case_0

theorem eo__24eo_5fprog_5fbv_2dzero_2dule_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_2dzero_2dule.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_2dzero_2dule
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_2dzero_2dule s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_zero_ule x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_2dzero_2dule_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_bitblast_step.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_bitblast_step.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_bitblast_step.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_bitblast_step.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_bitblast_step.case_0
  store_step with ih.eo__24bv_5fmk_5fbitblast_5fstep s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  have h_req_v11 := (show requires_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep s2 v7 v2 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v7 v2 with h_v7 h_v2 using hinv2 hG
    req_stuck h_v7 as hq_v7 using hinv2 hG
    store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
    store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v8 hinv3 s3 v5 v8
    store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v2 h_v9 hinv4 s4 v2 v9
    req_done hinv5 hG with h_v10 using hq_v7)
  store_step with h_req_v11 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_req_v11 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv6 hG with h_v11 in EoCases.__eo_prog_bv_bitblast_step.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_bv_bitblast_step`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_bitblast_step.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_bitblast_step.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_bv_bitblast_step.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_bv_bitblast_step` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_5fbitblast_5fstep.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_bitblast_step x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_bitblast_step.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_bitblast_step
  unfold EoCases.__eo_prog_bv_bitblast_step.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_5fbitblast_5fstep s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_bitblast_step x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_5fbitblast_5fstep.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_5fbitblast_5fstep
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_bitblast_step.case_0

theorem eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_5fbitblast_5fstep.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_5fbitblast_5fstep
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_5fbitblast_5fstep s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_bitblast_step x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_5fbitblast_5fstep_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_poly_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_poly_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_poly_norm.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_poly_norm.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_poly_norm.case_0
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24bv_5fbitwidth s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_z s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  have h_ite_v24 := (show if_1_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s5 v10 v5 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with ih.eo__24eo_5ftypeof s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 v10
      store_step with ih.eo__24bv_5fbitwidth s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 v11
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_is_neg s7 e_v13 (by rw [he_v13]; rfl) h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v12 he_v13 e_v13 v12
      have h_ite_v19 := (show if_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s8 v13 v5 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_term h_v13 with ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩
        · ite_branch hbv_14
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v13 v13
          ite_done hinv9 hG with (eo_ite_true_rep _ hx_14 h_v14)
        · ite_branch hbv_14
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s8 2#u32 (2) (by rfl) hinv8 h64 as ⟨v15, s9, hinv9, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v13 v13
          store_step with ih.eo__24eo_5ftypeof s9 v5 _ hinv9 h64 (hG.rem hrem) h_v5 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 h_v15 dropping
          store_step with ih.eo__24bv_5fbitwidth s10 v16 _ hinv10 h64 (hG.rem hrem) h_v16 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v15 dropping h_v16 v16
          step as ⟨e_v18, he_v18⟩
          store_step with Store.builtin_spec_pow s11 e_v18 (by rw [he_v18]; rfl) h_v15 h_v17 hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v15 h_v17 he_v18 e_v18 v15 v17
          ite_done hinv12 hG with (eo_ite_false_rep _ hx_14 h_v18)
        · ite_branch hbv_14
          ite_stuck hinv8 hG with hx_14)
      store_step with h_ite_v19 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_ite_v19 h_v13 v13
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_11 h_v19)
    · ite_branch hbv_11
      store_step with CtorSpec.eo_int_2epow2.constant s5 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 v10
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v7 h_v20 dropping
      store_step with ih.eo__24bv_5fbitwidth s7 v21 _ hinv7 h64 (hG.rem hrem) h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v5 h_v7 h_v20 dropping h_v21 v21
      store_step with Store.apply_mk_rep s8 v20 v22 _ _ hinv8 h64 h_v20 h_v22 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v20 h_v22 v20 v22
      ite_done hinv9 hG with (eo_ite_false_rep _ hx_11 h_v23)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v24 as ⟨v24, s6, hinv6, h_v24⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_ite_v24 h_v10 hinv5 s5 v10
  store_step with ih.eo__24poly_5fmod_5fcoeffs s6 v7 v24 _ _ hinv6 h64 (hG.rem hrem) h_v7 h_v24 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v24 h_v7 hinv6 s6 v24 v7
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying h_v2 h_v5 h_v25 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v27, s9, hinv9, h_v27⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping hinv8 s8
  store_step with ih.eo__24bv_5fbitwidth s9 v27 _ hinv9 h64 (hG.rem hrem) h_v27 as ⟨v28, s10, hinv10, h_v28⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v27 hinv9 s9 v27
  step as ⟨e_v29, he_v29⟩
  store_step with Store.builtin_spec_is_z s10 e_v29 (by rw [he_v29]; rfl) h_v28 hinv10 h64 as ⟨v29, s11, hinv11, h_v29⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v28 he_v29 hinv10 e_v29 s10 v28
  have h_ite_v43 := (show if_3_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s11 v29 v5 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s11
    rcases Store.boolean_value_term h_v29 with ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩
    · ite_branch hbv_30
      store_step with ih.eo__24eo_5ftypeof s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v30, s12, hinv12, h_v30⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v29 v29
      store_step with ih.eo__24bv_5fbitwidth s12 v30 _ hinv12 h64 (hG.rem hrem) h_v30 as ⟨v31, s13, hinv13, h_v31⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v30 v30
      step as ⟨e_v32, he_v32⟩
      store_step with Store.builtin_spec_is_neg s13 e_v32 (by rw [he_v32]; rfl) h_v31 hinv13 h64 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v31 he_v32 e_v32 v31
      have h_ite_v38 := (show if_2_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s14 v32 v5 ⦃ r s' => s'.Inv ∧ s14.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_2_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s14
        rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
        · ite_branch hbv_33
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v33, s15, hinv15, h_v33⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v32 v32
          ite_done hinv15 hG with (eo_ite_true_rep _ hx_33 h_v33)
        · ite_branch hbv_33
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s14 2#u32 (2) (by rfl) hinv14 h64 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v32 v32
          store_step with ih.eo__24eo_5ftypeof s15 v5 _ hinv15 h64 (hG.rem hrem) h_v5 as ⟨v35, s16, hinv16, h_v35⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 h_v34 dropping
          store_step with ih.eo__24bv_5fbitwidth s16 v35 _ hinv16 h64 (hG.rem hrem) h_v35 as ⟨v36, s17, hinv17, h_v36⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 h_v34 dropping h_v35 v35
          step as ⟨e_v37, he_v37⟩
          store_step with Store.builtin_spec_pow s17 e_v37 (by rw [he_v37]; rfl) h_v34 h_v36 hinv17 h64 as ⟨v37, s18, hinv18, h_v37⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v34 h_v36 he_v37 e_v37 v34 v36
          ite_done hinv18 hG with (eo_ite_false_rep _ hx_33 h_v37)
        · ite_branch hbv_33
          ite_stuck hinv14 hG with hx_33)
      store_step with h_ite_v38 as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_ite_v38 h_v32 v32
      ite_done hinv15 hG with (eo_ite_true_rep _ hx_30 h_v38)
    · ite_branch hbv_30
      store_step with CtorSpec.eo_int_2epow2.constant s11 hinv11 h64 as ⟨v39, s12, hinv12, h_v39⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v29 v29
      store_step with ih.eo__24eo_5ftypeof s12 v5 _ hinv12 h64 (hG.rem hrem) h_v5 as ⟨v40, s13, hinv13, h_v40⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 h_v39 dropping
      store_step with ih.eo__24bv_5fbitwidth s13 v40 _ hinv13 h64 (hG.rem hrem) h_v40 as ⟨v41, s14, hinv14, h_v41⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 h_v39 dropping h_v40 v40
      store_step with Store.apply_mk_rep s14 v39 v41 _ _ hinv14 h64 h_v39 h_v41 as ⟨v42, s15, hinv15, h_v42⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_v39 h_v41 v39 v41
      ite_done hinv15 hG with (eo_ite_false_rep _ hx_30 h_v42)
    · ite_branch hbv_30
      ite_stuck hinv11 hG with hx_30)
  store_step with h_ite_v43 as ⟨v43, s12, hinv12, h_v43⟩ growing hG carrying h_v2 h_v5 h_v25 h_v26 dropping h_ite_v43 h_v29 hinv11 s11 v29
  store_step with ih.eo__24poly_5fmod_5fcoeffs s12 v26 v43 _ _ hinv12 h64 (hG.rem hrem) h_v26 h_v43 as ⟨v44, s13, hinv13, h_v44⟩ growing hG carrying h_v2 h_v5 h_v25 dropping h_v26 h_v43 hinv12 s12 v26 v43
  step as ⟨e_v45, he_v45⟩
  store_step with Store.builtin_spec_eq s13 e_v45 (by rw [he_v45]; rfl) h_v25 h_v44 hinv13 h64 as ⟨v45, s14, hinv14, h_v45⟩ growing hG carrying h_v2 h_v5 dropping h_v25 h_v44 he_v45 hinv13 e_v45 s13 v25 v44
  store_step with Store.literal_boolean_spec s14 true hinv14 h64 as ⟨v46, s15, hinv15, h_v46⟩ growing hG carrying h_v2 h_v5 h_v45 dropping hinv14 s14
  have h_req_v50 := (show requires_4_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s15 v45 v46 v5 v2 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_4_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s15
    req_same v45 v46 with h_v45 h_v46 using hinv15 hG
    req_stuck h_v45 as hq_v45 using hinv15 hG
    store_step with CtorSpec.eo__3d.constant s15 hinv15 h64 as ⟨v47, s16, hinv16, h_v47⟩ growing hG carrying h_v2 h_v5 dropping h_v45 h_v46 hinv15 s15 v45 v46
    store_step with Store.apply_rep s16 v47 v5 _ _ hinv16 h64 h_v47 h_v5 (by ns_tac) (by ns_tac) as ⟨v48, s17, hinv17, h_v48⟩ growing hG carrying h_v2 dropping h_v47 h_v5 hinv16 s16 v47 v5
    store_step with Store.apply_rep s17 v48 v2 _ _ hinv17 h64 h_v48 h_v2 (by ns_tac) (by ns_tac) as ⟨v49, s18, hinv18, h_v49⟩ growing hG carrying dropping h_v2 h_v48 hinv17 s17 v2 v48
    req_done hinv18 hG with h_v49 using hq_v45)
  store_step with h_req_v50 as ⟨v50, s19, hinv19, h_v50⟩ growing hG carrying dropping h_req_v50 h_v2 h_v45 h_v46 h_v5 hinv15 s15 v2 v45 v46 v5
  case_done hinv19 hG with h_v50 in EoCases.__eo_prog_bv_poly_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_bv_poly_norm`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_poly_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_poly_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_bv_poly_norm.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_bv_poly_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_5fpoly_5fnorm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_bv_poly_norm x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_poly_norm.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_poly_norm
  unfold EoCases.__eo_prog_bv_poly_norm.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_poly_norm x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_5fpoly_5fnorm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_poly_norm.case_0

theorem eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_5fpoly_5fnorm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fbv_5fpoly_5fnorm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_bv_poly_norm x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_poly_norm_eq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_poly_norm_eq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v2 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a1 h_v9 h_v12 h_v16 h_v18 h_v19 dropping h_v11 h_v13 h_v15 h_v2 hinv2 s2 v11 v13 v15 v2
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a1 as ⟨v22, x_v22, h_v22⟩ else hinv3 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v22 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v24 as ⟨v27, v28, x_v27, x_v28, h_v27, h_v28, hn_v27, hn_v28⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v29, s4, hinv4, h_v29⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v25 h_v27 h_v28 dropping h_a1 h_v18 h_v20 h_v22 h_v24 hinv3 s3 v18 v20 v22 v24
  pat_same v27 v29 with h_v27 h_v29 using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v31 as ⟨v34, v35, x_v34, x_v35, h_v34, h_v35, hn_v34, hn_v35⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvmul.constant s4 hinv4 h64 as ⟨v36, s5, hinv5, h_v36⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v25 h_v32 h_v34 h_v35 dropping h_v27 h_v28 h_v29 h_v31 hinv4 s4 v27 v28 v29 v31
  pat_same v34 v36 with h_v34 h_v36 using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v32 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v38 as ⟨v41, v42, x_v41, x_v42, h_v41, h_v42, hn_v41, hn_v42⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvmul.constant s5 hinv5 h64 as ⟨v43, s6, hinv6, h_v43⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v25 h_v35 h_v39 h_v41 h_v42 dropping h_v32 h_v34 h_v36 h_v38 hinv5 s5 v32 v34 v36 v38
  pat_same v41 v43 with h_v41 h_v43 using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v45 as ⟨v48, v49, x_v48, x_v49, h_v48, h_v49, hn_v48, hn_v49⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvsub.constant s6 hinv6 h64 as ⟨v50, s7, hinv7, h_v50⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v25 h_v35 h_v39 h_v46 h_v48 h_v49 dropping h_v41 h_v42 h_v43 h_v45 hinv6 s6 v41 v42 v43 v45
  pat_same v48 v50 with h_v48 h_v50 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_same v49 v12 with h_v49 h_v12 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_same v46 v9 with h_v46 h_v9 using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v25 as ⟨v52, v53, x_v52, x_v53, h_v52, h_v53, hn_v52, hn_v53⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v52 as ⟨v55, v56, x_v55, x_v56, h_v55, h_v56, hn_v55, hn_v56⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvmul.constant s7 hinv7 h64 as ⟨v57, s8, hinv8, h_v57⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v35 h_v39 h_v53 h_v55 h_v56 dropping h_v25 h_v46 h_v48 h_v49 h_v50 h_v52 hinv7 s7 v25 v46 v48 v49 v50 v52
  pat_same v55 v57 with h_v55 h_v57 using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v53 as ⟨v59, v60, x_v59, x_v60, h_v59, h_v60, hn_v59, hn_v60⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v59 as ⟨v62, v63, x_v62, x_v63, h_v62, h_v63, hn_v62, hn_v63⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvmul.constant s8 hinv8 h64 as ⟨v64, s9, hinv9, h_v64⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v35 h_v39 h_v56 h_v60 h_v62 h_v63 dropping h_v53 h_v55 h_v57 h_v59 hinv8 s8 v53 v55 v57 v59
  pat_same v62 v64 with h_v62 h_v64 using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v63 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_unapply h_v66 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  store_step with CtorSpec.eo_bvsub.constant s9 hinv9 h64 as ⟨v71, s10, hinv10, h_v71⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v35 h_v39 h_v56 h_v60 h_v67 h_v69 h_v70 dropping h_v62 h_v63 h_v64 h_v66 hinv9 s9 v62 v63 v64 v66
  pat_same v69 v71 with h_v69 h_v71 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_same v70 v19 with h_v70 h_v19 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_same v67 v16 with h_v67 h_v16 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  pat_same v60 v39 with h_v60 h_v39 using hinv10 else hinv10 hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  step as ⟨e_v72, he_v72⟩
  store_step with Store.builtin_spec_to_z s10 e_v72 (by rw [he_v72]; rfl) h_v39 hinv10 h64 as ⟨v72, s11, hinv11, h_v72⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v35 h_v56 dropping h_v39 h_v60 h_v67 h_v69 h_v70 h_v71 he_v72 hinv10 e_v72 s10 v39 v60 v67 v69 v70 v71
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by rfl) hinv11 h64 as ⟨v73, s12, hinv12, h_v73⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v35 h_v56 h_v72 dropping hinv11 s11
  have h_req_v93 := (show requires_2_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s12 v72 v73 v35 v56 v12 v9 v19 v16 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s12
    req_same v72 v73 with h_v72 h_v73 using hinv12 hG
    req_stuck h_v72 as hq_v72 using hinv12 hG
    step as ⟨e_v74, he_v74⟩
    store_step with Store.builtin_spec_to_z s12 e_v74 (by rw [he_v74]; rfl) h_v35 hinv12 h64 as ⟨v74, s13, hinv13, h_v74⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v56 dropping h_v35 h_v72 h_v73 he_v74 hinv12 e_v74 s12 v35 v72 v73
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s13 2#u32 (2) (by rfl) hinv13 h64 as ⟨v75, s14, hinv14, h_v75⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v56 h_v74 dropping hinv13 s13
    step as ⟨e_v76, he_v76⟩
    store_step with Store.builtin_spec_int_mod s14 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv14 h64 as ⟨v76, s15, hinv15, h_v76⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v56 dropping h_v74 h_v75 he_v76 hinv14 e_v76 s14 v74 v75
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s15 1#u32 (1) (by rfl) hinv15 h64 as ⟨v77, s16, hinv16, h_v77⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v56 h_v76 dropping hinv15 s15
    have h_req_v92 := (show requires_1_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s16 v76 v77 v56 v12 v9 v19 v16 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_1_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s16
      req_same v76 v77 with h_v76 h_v77 using hinv16 hG
      req_stuck h_v76 as hq_v76 using hinv16 hG
      step as ⟨e_v78, he_v78⟩
      store_step with Store.builtin_spec_to_z s16 e_v78 (by rw [he_v78]; rfl) h_v56 hinv16 h64 as ⟨v78, s17, hinv17, h_v78⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 dropping h_v56 h_v76 h_v77 he_v78 hinv16 e_v78 s16 v56 v76 v77
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s17 2#u32 (2) (by rfl) hinv17 h64 as ⟨v79, s18, hinv18, h_v79⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v78 dropping hinv17 s17
      step as ⟨e_v80, he_v80⟩
      store_step with Store.builtin_spec_int_mod s18 e_v80 (by rw [he_v80]; rfl) h_v78 h_v79 hinv18 h64 as ⟨v80, s19, hinv19, h_v80⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 dropping h_v78 h_v79 he_v80 hinv18 e_v80 s18 v78 v79
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s19 1#u32 (1) (by rfl) hinv19 h64 as ⟨v81, s20, hinv20, h_v81⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v80 dropping hinv19 s19
      have h_req_v91 := (show requires_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s20 v80 v81 v12 v9 v19 v16 ⦃ r s' => s'.Inv ∧ s20.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s20
        req_same v80 v81 with h_v80 h_v81 using hinv20 hG
        req_stuck h_v80 as hq_v80 using hinv20 hG
        store_step with CtorSpec.eo__3d.constant s20 hinv20 h64 as ⟨v82, s21, hinv21, h_v82⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 dropping h_v80 h_v81 hinv20 s20 v80 v81
        store_step with CtorSpec.eo__3d.constant s21 hinv21 h64 as ⟨v83, s22, hinv22, h_v83⟩ growing hG carrying h_v9 h_v12 h_v16 h_v19 h_v82 dropping hinv21 s21
        store_step with Store.apply_rep s22 v83 v12 _ _ hinv22 h64 h_v83 h_v12 (by ns_tac) (by ns_tac) as ⟨v84, s23, hinv23, h_v84⟩ growing hG carrying h_v9 h_v16 h_v19 h_v82 dropping h_v12 h_v83 hinv22 s22 v12 v83
        store_step with Store.apply_rep s23 v84 v9 _ _ hinv23 h64 h_v84 h_v9 (by ns_tac) (by ns_tac) as ⟨v85, s24, hinv24, h_v85⟩ growing hG carrying h_v16 h_v19 h_v82 dropping h_v84 h_v9 hinv23 s23 v84 v9
        store_step with Store.apply_rep s24 v82 v85 _ _ hinv24 h64 h_v82 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s25, hinv25, h_v86⟩ growing hG carrying h_v16 h_v19 dropping h_v82 h_v85 hinv24 s24 v82 v85
        store_step with CtorSpec.eo__3d.constant s25 hinv25 h64 as ⟨v87, s26, hinv26, h_v87⟩ growing hG carrying h_v16 h_v19 h_v86 dropping hinv25 s25
        store_step with Store.apply_rep s26 v87 v19 _ _ hinv26 h64 h_v87 h_v19 (by ns_tac) (by ns_tac) as ⟨v88, s27, hinv27, h_v88⟩ growing hG carrying h_v16 h_v86 dropping h_v19 h_v87 hinv26 s26 v19 v87
        store_step with Store.apply_rep s27 v88 v16 _ _ hinv27 h64 h_v88 h_v16 (by ns_tac) (by ns_tac) as ⟨v89, s28, hinv28, h_v89⟩ growing hG carrying h_v86 dropping h_v16 h_v88 hinv27 s27 v16 v88
        store_step with Store.apply_rep s28 v86 v89 _ _ hinv28 h64 h_v86 h_v89 (by ns_tac) (by ns_tac) as ⟨v90, s29, hinv29, h_v90⟩ growing hG carrying dropping h_v86 h_v89 hinv28 s28 v86 v89
        req_done hinv29 hG with h_v90 using hq_v80)
      store_step with h_req_v91 as ⟨v91, s30, hinv30, h_v91⟩ growing hG carrying dropping h_req_v91 h_v12 h_v16 h_v19 h_v80 h_v81 h_v9 hinv20 s20 v12 v16 v19 v80 v81 v9
      req_done hinv30 hG with h_v91 using hq_v76)
    store_step with h_req_v92 as ⟨v92, s31, hinv31, h_v92⟩ growing hG carrying dropping h_req_v92 h_v12 h_v16 h_v19 h_v56 h_v76 h_v77 h_v9 hinv16 s16 v12 v16 v19 v56 v76 v77 v9
    req_done hinv31 hG with h_v92 using hq_v72)
  store_step with h_req_v93 as ⟨v93, s32, hinv32, h_v93⟩ growing hG carrying dropping h_req_v93 h_v12 h_v16 h_v19 h_v35 h_v56 h_v72 h_v73 h_v9 hinv12 s12 v12 v16 v19 v35 v56 v72 v73 v9
  case_done hinv32 hG with h_v93 in EoCases.__eo_prog_bv_poly_norm_eq.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v24 hn_v25 hn_v27 hn_v28 hn_v31 hn_v32 hn_v34 hn_v35 hn_v38 hn_v39 hn_v41 hn_v42 hn_v45 hn_v46 hn_v48 hn_v49 hn_v52 hn_v53 hn_v55 hn_v56 hn_v59 hn_v60 hn_v62 hn_v63 hn_v66 hn_v67 hn_v69 hn_v70

/-- Case 0 of `$eo_prog_bv_poly_norm_eq`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_bv_poly_norm_eq.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_bv_poly_norm_eq.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_bv_poly_norm_eq.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0

/-- logos's `__eo_prog_bv_poly_norm_eq` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_bv_poly_norm_eq x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_bv_poly_norm_eq.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_bv_poly_norm_eq
  unfold EoCases.__eo_prog_bv_poly_norm_eq.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_bv_poly_norm_eq x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_bv_poly_norm_eq.case_0

theorem eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_bv_poly_norm_eq x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fbv_5fpoly_5fnorm_5feq_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_chain_m_resolution.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_chain_m_resolution.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_chain_m_resolution.case_0
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_a3
  store_step with ih.eo__24chain_5fm_5fresolve s1 v1 a1 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_v1 h_a1 h_a2 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s2 e_v4 (by rw [he_v4]; rfl) h_v2 h_v3 hinv2 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_v2 h_v3 he_v4 hinv2 e_v4 s2 v2 v3
  store_step with ih.eo__24from_5fclause s3 v4 _ hinv3 h64 (hG.rem hrem) h_v4 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_v4 hinv3 s3 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_eq s4 e_v6 (by rw [he_v6]; rfl) h_v5 h_a0 hinv4 h64 as ⟨v6, s5, hinv5, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_v5 he_v6 hinv4 e_v6 s4 v5
  have h_ite_v13 := (show if_0_eo__24eo_5fprog_5fchain_5fm_5fresolution s5 v6 v1 a1 a2 a0 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24eo_5fprog_5fchain_5fm_5fresolution
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v7, s6, hinv6, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_v6 v6
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_7 h_v7)
    · ite_branch hbv_7
      store_step with CtorSpec.eo_or.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 dropping h_v6 v6
      store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v8 dropping
      store_step with ih.eo__24chain_5fm_5fresolve s7 v1 a1 a2 _ _ _ hinv7 h64 (hG.rem hrem) h_v1 h_a1 h_a2 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v8 h_v9 dropping h_a1 h_a2 h_v1 v1
      step as ⟨e_v11, he_v11⟩
      store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s8 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv8 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v8 dropping h_v10 h_v9 he_v11 e_v11 v10 v9
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_list_minclude n ih.eo__24eo_5fis_5flist_5fnil s9 e_v12 (by rw [he_v12]; rfl) h_v8 h_a0 h_v11 hinv9 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 dropping h_v11 h_v8 he_v12 hinv9 e_v12 s9 v11 v8
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_7 h_v12)
    · ite_branch hbv_7
      ite_stuck hinv5 hG with hx_7)
  store_step with h_ite_v13 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_a0 dropping h_a1 h_a2 h_ite_v13 h_v1 h_v6 hinv5 s5 v1 v6
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_a0 h_v13 dropping hinv6 s6
  have h_req_v15 := (show requires_1_eo__24eo_5fprog_5fchain_5fm_5fresolution s7 v13 v14 a0 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24eo_5fprog_5fchain_5fm_5fresolution
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    req_same v13 v14 with h_v13 h_v14 using hinv7 hG
    req_stuck h_v13 as hq_v13 using hinv7 hG
    req_done hinv7 hG with h_a0 using hq_v13)
  store_step with h_req_v15 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying dropping h_a0 h_req_v15 h_v13 h_v14 hinv7 s7 v13 v14
  case_done hinv8 hG with h_v15 in EoCases.__eo_prog_chain_m_resolution.case_0 using hn_a0 hn_a1 hn_a2

/-- Case 0 of `$eo_prog_chain_m_resolution`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fchain_5fm_5fresolution s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_chain_m_resolution.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_chain_m_resolution.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fchain_5fm_5fresolution s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fchain_5fm_5fresolution case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_chain_m_resolution` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fchain_5fm_5fresolution.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_chain_m_resolution x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_chain_m_resolution.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_chain_m_resolution
  unfold EoCases.__eo_prog_chain_m_resolution.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fchain_5fm_5fresolution s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_chain_m_resolution x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fchain_5fm_5fresolution.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fchain_5fm_5fresolution
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_chain_m_resolution.case_0

theorem eo__24eo_5fprog_5fchain_5fm_5fresolution_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fchain_5fm_5fresolution.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fchain_5fm_5fresolution
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fchain_5fm_5fresolution s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_chain_m_resolution x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fchain_5fm_5fresolution_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fchain_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fchain_5fresolution s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_chain_resolution.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_chain_resolution.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fchain_5fresolution
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a2 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_chain_resolution.case_0
  store_step with ih.eo__24chain_5fm_5fresolve s v1 a0 a1 _ _ _ hinv h64 hrem h_v1 h_a0 h_a1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_a1 h_a2 h_v1 v1
  store_step with ih.eo__24from_5fclause s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_v2 hinv1 s1 v2
  case_done hinv2 hG with h_v3 in EoCases.__eo_prog_chain_resolution.case_0 using hn_a0 hn_a1

/-- Case 0 of `$eo_prog_chain_resolution`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fchain_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fchain_5fresolution s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_chain_resolution.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_chain_resolution.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fchain_5fresolution s a0 a1 a2 = case_0_eo__24eo_5fprog_5fchain_5fresolution s a0 a1 a2 from by
    unfold try_0_eo__24eo_5fprog_5fchain_5fresolution case_0_eo__24eo_5fprog_5fchain_5fresolution
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fchain_5fresolution_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1

/-- logos's `__eo_prog_chain_resolution` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fchain_5fresolution.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_chain_resolution x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_chain_resolution.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_chain_resolution
  unfold EoCases.__eo_prog_chain_resolution.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fchain_5fresolution_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fchain_5fresolution s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_chain_resolution x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fchain_5fresolution.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fchain_5fresolution
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fchain_5fresolution_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_chain_resolution.case_0

theorem eo__24eo_5fprog_5fchain_5fresolution_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fchain_5fresolution.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fchain_5fresolution
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fchain_5fresolution s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_chain_resolution x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fchain_5fresolution_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fand_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fand_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_and_neg.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_and_neg.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fand_5fneg
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with Store.apply_rep s1 v0 a0 _ _ hinv1 h64 h_v0 h_a0 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 hinv1 s1 v0
  store_step with ih.eo__24lower_5fnot_5fand s2 a0 _ hinv2 h64 (hG.rem hrem) h_a0 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v1 dropping h_a0 hinv2 s2
  store_step with Store.apply_mk_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_v1 h_v2 hinv3 s3 v1 v2
  case_done hinv4 hG with h_v3 in EoCases.__eo_prog_cnf_and_neg.case_0 using hn_a0

/-- logos's `__eo_prog_cnf_and_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fand_5fneg.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_and_neg x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_and_neg.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_and_neg
  unfold EoCases.__eo_prog_cnf_and_neg.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fand_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fand_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_and_neg x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fand_5fneg.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fand_5fneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fcnf_5fand_5fneg_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_and_neg.case_0

theorem eo__24eo_5fprog_5fcnf_5fand_5fneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fand_5fneg.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fand_5fneg
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fand_5fneg s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_and_neg x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fand_5fneg_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fand_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fand_5fpos s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_and_pos.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_and_pos.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fand_5fpos
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v0 v2 _ _ hinv3 h64 h_v0 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v2 hinv3 s3 v0 v2
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_and.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v3 h_v4 dropping hinv5 s5
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s6 e_v6 (by rw [he_v6]; rfl) h_v5 h_a0 h_a1 hinv6 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v3 h_v4 dropping h_a0 h_a1 h_v5 he_v6 hinv6 e_v6 s6 v5
  store_step with Store.apply_mk_rep s7 v4 v6 _ _ hinv7 h64 h_v4 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v3 dropping h_v4 h_v6 hinv7 s7 v4 v6
  store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v3 h_v7 dropping hinv8 s8
  store_step with Store.apply_mk_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v3 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with Store.apply_mk_rep s10 v3 v9 _ _ hinv10 h64 h_v3 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v3 h_v9 hinv10 s10 v3 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_cnf_and_pos.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_cnf_and_pos` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fand_5fpos.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_cnf_and_pos x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_and_pos.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_and_pos
  unfold EoCases.__eo_prog_cnf_and_pos.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fand_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fcnf_5fand_5fpos s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_and_pos x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fand_5fpos.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fcnf_5fand_5fpos
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fcnf_5fand_5fpos_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_cnf_and_pos.case_0

theorem eo__24eo_5fprog_5fcnf_5fand_5fpos_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fand_5fpos.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fcnf_5fand_5fpos
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fand_5fpos s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_cnf_and_pos x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fand_5fpos_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_neg1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_neg1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_equiv_neg1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v12 v5 _ _ hinv7 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v11 dropping h_v12 h_v5 hinv7 s7 v12 v5
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v11 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v14 v2 _ _ hinv9 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 h_v13 dropping h_v14 h_v2 hinv9 s9 v14 v2
  store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v11 h_v13 h_v15 dropping hinv10 s10
  store_step with Store.apply_rep s11 v15 v16 _ _ hinv11 h64 h_v15 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v11 h_v13 dropping h_v15 h_v16 hinv11 s11 v15 v16
  store_step with Store.apply_rep s12 v13 v17 _ _ hinv12 h64 h_v13 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v11 dropping h_v13 h_v17 hinv12 s12 v13 v17
  store_step with Store.apply_rep s13 v11 v18 _ _ hinv13 h64 h_v11 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying dropping h_v11 h_v18 hinv13 s13 v11 v18
  case_done hinv14 hG with h_v19 in EoCases.__eo_prog_cnf_equiv_neg1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_equiv_neg1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_equiv_neg1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_equiv_neg1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fequiv_5fneg1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_equiv_neg1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_equiv_neg1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_equiv_neg1
  unfold EoCases.__eo_prog_cnf_equiv_neg1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_equiv_neg1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fequiv_5fneg1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_equiv_neg1.case_0

theorem eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fequiv_5fneg1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fequiv_5fneg1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_equiv_neg1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_neg2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_neg2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_equiv_neg2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__3d.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with CtorSpec.eo_not.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v13 v5 _ _ hinv8 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v11 h_v12 dropping h_v13 h_v5 hinv8 s8 v13 v5
  store_step with Store.apply_rep s9 v12 v14 _ _ hinv9 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v11 dropping h_v12 h_v14 hinv9 s9 v12 v14
  store_step with CtorSpec.eo_or.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v11 h_v15 dropping hinv10 s10
  store_step with CtorSpec.eo_not.constant s11 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v11 h_v15 h_v16 dropping hinv11 s11
  store_step with Store.apply_rep s12 v17 v2 _ _ hinv12 h64 h_v17 h_v2 (by ns_tac) (by ns_tac) as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v11 h_v15 h_v16 dropping h_v17 h_v2 hinv12 s12 v17 v2
  store_step with Store.apply_rep s13 v16 v18 _ _ hinv13 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v11 h_v15 dropping h_v16 h_v18 hinv13 s13 v16 v18
  store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v11 h_v15 h_v19 dropping hinv14 s14
  store_step with Store.apply_rep s15 v19 v20 _ _ hinv15 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v11 h_v15 dropping h_v19 h_v20 hinv15 s15 v19 v20
  store_step with Store.apply_rep s16 v15 v21 _ _ hinv16 h64 h_v15 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v11 dropping h_v15 h_v21 hinv16 s16 v15 v21
  store_step with Store.apply_rep s17 v11 v22 _ _ hinv17 h64 h_v11 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying dropping h_v11 h_v22 hinv17 s17 v11 v22
  case_done hinv18 hG with h_v23 in EoCases.__eo_prog_cnf_equiv_neg2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_equiv_neg2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_equiv_neg2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_equiv_neg2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fequiv_5fneg2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_equiv_neg2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_equiv_neg2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_equiv_neg2
  unfold EoCases.__eo_prog_cnf_equiv_neg2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_equiv_neg2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fequiv_5fneg2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_equiv_neg2.case_0

theorem eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fequiv_5fneg2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fequiv_5fneg2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_equiv_neg2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fequiv_5fneg2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_pos1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_pos1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_equiv_pos1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv8 s8
  store_step with CtorSpec.eo_not.constant s9 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v13 h_v14 dropping hinv9 s9
  store_step with Store.apply_rep s10 v15 v5 _ _ hinv10 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v13 h_v14 dropping h_v15 h_v5 hinv10 s10 v15 v5
  store_step with Store.apply_rep s11 v14 v16 _ _ hinv11 h64 h_v14 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v16 hinv11 s11 v14 v16
  store_step with CtorSpec.eo_or.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v13 h_v17 dropping hinv12 s12
  store_step with Store.apply_rep s13 v18 v2 _ _ hinv13 h64 h_v18 h_v2 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v13 h_v17 dropping h_v18 h_v2 hinv13 s13 v18 v2
  store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v13 h_v17 h_v19 dropping hinv14 s14
  store_step with Store.apply_rep s15 v19 v20 _ _ hinv15 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v13 h_v17 dropping h_v19 h_v20 hinv15 s15 v19 v20
  store_step with Store.apply_rep s16 v17 v21 _ _ hinv16 h64 h_v17 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v13 dropping h_v17 h_v21 hinv16 s16 v17 v21
  store_step with Store.apply_rep s17 v13 v22 _ _ hinv17 h64 h_v13 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying dropping h_v13 h_v22 hinv17 s17 v13 v22
  case_done hinv18 hG with h_v23 in EoCases.__eo_prog_cnf_equiv_pos1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_equiv_pos1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_equiv_pos1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_equiv_pos1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fequiv_5fpos1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_equiv_pos1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_equiv_pos1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_equiv_pos1
  unfold EoCases.__eo_prog_cnf_equiv_pos1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_equiv_pos1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fequiv_5fpos1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_equiv_pos1.case_0

theorem eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fequiv_5fpos1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fequiv_5fpos1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_equiv_pos1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_pos2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_equiv_pos2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_equiv_pos2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v14 v5 _ _ hinv9 h64 h_v14 h_v5 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v5 hinv9 s9 v14 v5
  store_step with CtorSpec.eo_or.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v13 h_v15 dropping hinv10 s10
  store_step with CtorSpec.eo_not.constant s11 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v13 h_v15 h_v16 dropping hinv11 s11
  store_step with Store.apply_rep s12 v17 v2 _ _ hinv12 h64 h_v17 h_v2 (by ns_tac) (by ns_tac) as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v13 h_v15 h_v16 dropping h_v17 h_v2 hinv12 s12 v17 v2
  store_step with Store.apply_rep s13 v16 v18 _ _ hinv13 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v13 h_v15 dropping h_v16 h_v18 hinv13 s13 v16 v18
  store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v13 h_v15 h_v19 dropping hinv14 s14
  store_step with Store.apply_rep s15 v19 v20 _ _ hinv15 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v13 h_v15 dropping h_v19 h_v20 hinv15 s15 v19 v20
  store_step with Store.apply_rep s16 v15 v21 _ _ hinv16 h64 h_v15 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v13 dropping h_v15 h_v21 hinv16 s16 v15 v21
  store_step with Store.apply_rep s17 v13 v22 _ _ hinv17 h64 h_v13 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying dropping h_v13 h_v22 hinv17 s17 v13 v22
  case_done hinv18 hG with h_v23 in EoCases.__eo_prog_cnf_equiv_pos2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_equiv_pos2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_equiv_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_equiv_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_equiv_pos2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_equiv_pos2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fequiv_5fpos2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_equiv_pos2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_equiv_pos2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_equiv_pos2
  unfold EoCases.__eo_prog_cnf_equiv_pos2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_equiv_pos2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fequiv_5fpos2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_equiv_pos2.case_0

theorem eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fequiv_5fpos2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fequiv_5fpos2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_equiv_pos2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fequiv_5fpos2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_neg1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_neg1.case_0
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_implies_neg1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__3d_3e.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v5 h_v7 dropping h_v2 h_v9 hinv4 s4 v2 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v5 h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v12 v5 _ _ hinv7 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 dropping h_v12 h_v5 hinv7 s7 v12 v5
  store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v11 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v13 v14 _ _ hinv9 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 dropping h_v13 h_v14 hinv9 s9 v13 v14
  store_step with Store.apply_rep s10 v11 v15 _ _ hinv10 h64 h_v11 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v11 h_v15 hinv10 s10 v11 v15
  case_done hinv11 hG with h_v16 in EoCases.__eo_prog_cnf_implies_neg1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_implies_neg1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d_3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.imp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_implies_neg1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_implies_neg1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fimplies_5fneg1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_implies_neg1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_implies_neg1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_implies_neg1
  unfold EoCases.__eo_prog_cnf_implies_neg1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_implies_neg1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fimplies_5fneg1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_implies_neg1.case_0

theorem eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fimplies_5fneg1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fimplies_5fneg1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_implies_neg1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_neg2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_neg2.case_0
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_implies_neg2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__3d_3e.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v7 dropping h_v5 h_v8 hinv3 s3 v5 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v11 dropping hinv6 s6
  store_step with CtorSpec.eo_not.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v11 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v13 v2 _ _ hinv8 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v11 h_v12 dropping h_v13 h_v2 hinv8 s8 v13 v2
  store_step with Store.apply_rep s9 v12 v14 _ _ hinv9 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 dropping h_v12 h_v14 hinv9 s9 v12 v14
  store_step with Store.literal_boolean_spec s10 false hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v11 h_v15 dropping hinv10 s10
  store_step with Store.apply_rep s11 v15 v16 _ _ hinv11 h64 h_v15 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v11 dropping h_v15 h_v16 hinv11 s11 v15 v16
  store_step with Store.apply_rep s12 v11 v17 _ _ hinv12 h64 h_v11 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying dropping h_v11 h_v17 hinv12 s12 v11 v17
  case_done hinv13 hG with h_v18 in EoCases.__eo_prog_cnf_implies_neg2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_implies_neg2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d_3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.imp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_implies_neg2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_implies_neg2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fimplies_5fneg2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_implies_neg2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_implies_neg2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_implies_neg2
  unfold EoCases.__eo_prog_cnf_implies_neg2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_implies_neg2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fimplies_5fneg2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_implies_neg2.case_0

theorem eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fimplies_5fneg2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fimplies_5fneg2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_implies_neg2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fimplies_5fneg2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_pos.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_pos.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_pos.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_implies_pos.case_0
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_implies_pos.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__3d_3e.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv8 s8
  store_step with CtorSpec.eo_not.constant s9 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v13 h_v14 dropping hinv9 s9
  store_step with Store.apply_rep s10 v15 v5 _ _ hinv10 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v13 h_v14 dropping h_v15 h_v5 hinv10 s10 v15 v5
  store_step with Store.apply_rep s11 v14 v16 _ _ hinv11 h64 h_v14 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v16 hinv11 s11 v14 v16
  store_step with CtorSpec.eo_or.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v13 h_v17 dropping hinv12 s12
  store_step with Store.apply_rep s13 v18 v2 _ _ hinv13 h64 h_v18 h_v2 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v13 h_v17 dropping h_v18 h_v2 hinv13 s13 v18 v2
  store_step with Store.literal_boolean_spec s14 false hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v13 h_v17 h_v19 dropping hinv14 s14
  store_step with Store.apply_rep s15 v19 v20 _ _ hinv15 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v13 h_v17 dropping h_v19 h_v20 hinv15 s15 v19 v20
  store_step with Store.apply_rep s16 v17 v21 _ _ hinv16 h64 h_v17 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v13 dropping h_v17 h_v21 hinv16 s16 v17 v21
  store_step with Store.apply_rep s17 v13 v22 _ _ hinv17 h64 h_v13 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying dropping h_v13 h_v22 hinv17 s17 v13 v22
  case_done hinv18 hG with h_v23 in EoCases.__eo_prog_cnf_implies_pos.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_implies_pos`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_implies_pos.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_implies_pos.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d_3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.imp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_implies_pos.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_implies_pos` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fimplies_5fpos.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_implies_pos x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_implies_pos.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_implies_pos
  unfold EoCases.__eo_prog_cnf_implies_pos.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fimplies_5fpos s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_implies_pos x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fimplies_5fpos.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fimplies_5fpos
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_implies_pos.case_0

theorem eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fimplies_5fpos.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fimplies_5fpos
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fimplies_5fpos s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_implies_pos x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fimplies_5fpos_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg1.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg1.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_neg1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_ite.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with Store.apply_rep s3 v11 v8 _ _ hinv3 h64 h_v11 h_v8 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v11 hinv3 s3 v11
  store_step with Store.apply_rep s4 v12 v5 _ _ hinv4 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v12 hinv4 s4 v12
  store_step with Store.apply_rep s5 v13 v2 _ _ hinv5 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v5 h_v8 h_v10 dropping h_v13 h_v2 hinv5 s5 v13 v2
  store_step with Store.apply_rep s6 v10 v14 _ _ hinv6 h64 h_v10 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v14 hinv6 s6 v10 v14
  store_step with CtorSpec.eo_or.constant s7 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v5 h_v8 h_v15 dropping hinv7 s7
  store_step with CtorSpec.eo_not.constant s8 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v5 h_v8 h_v15 h_v16 dropping hinv8 s8
  store_step with Store.apply_rep s9 v17 v8 _ _ hinv9 h64 h_v17 h_v8 (by ns_tac) (by ns_tac) as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v5 h_v15 h_v16 dropping h_v17 h_v8 hinv9 s9 v17 v8
  store_step with Store.apply_rep s10 v16 v18 _ _ hinv10 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v5 h_v15 dropping h_v16 h_v18 hinv10 s10 v16 v18
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v5 h_v15 h_v19 dropping hinv11 s11
  store_step with CtorSpec.eo_not.constant s12 hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v5 h_v15 h_v19 h_v20 dropping hinv12 s12
  store_step with Store.apply_rep s13 v21 v5 _ _ hinv13 h64 h_v21 h_v5 (by ns_tac) (by ns_tac) as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v15 h_v19 h_v20 dropping h_v21 h_v5 hinv13 s13 v21 v5
  store_step with Store.apply_rep s14 v20 v22 _ _ hinv14 h64 h_v20 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v15 h_v19 dropping h_v20 h_v22 hinv14 s14 v20 v22
  store_step with Store.literal_boolean_spec s15 false hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v15 h_v19 h_v23 dropping hinv15 s15
  store_step with Store.apply_rep s16 v23 v24 _ _ hinv16 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v15 h_v19 dropping h_v23 h_v24 hinv16 s16 v23 v24
  store_step with Store.apply_rep s17 v19 v25 _ _ hinv17 h64 h_v19 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v15 dropping h_v19 h_v25 hinv17 s17 v19 v25
  store_step with Store.apply_rep s18 v15 v26 _ _ hinv18 h64 h_v15 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying dropping h_v15 h_v26 hinv18 s18 v15 v26
  case_done hinv19 hG with h_v27 in EoCases.__eo_prog_cnf_ite_neg1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_neg1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_neg1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_neg1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fneg1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_neg1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_neg1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_neg1
  unfold EoCases.__eo_prog_cnf_ite_neg1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_neg1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fneg1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fneg1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_neg1.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fneg1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fneg1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fneg1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_neg1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fneg1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg2.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg2.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_neg2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_ite.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with Store.apply_rep s3 v11 v8 _ _ hinv3 h64 h_v11 h_v8 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping h_v11 hinv3 s3 v11
  store_step with Store.apply_rep s4 v12 v5 _ _ hinv4 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v8 h_v10 dropping h_v12 h_v5 hinv4 s4 v12 v5
  store_step with Store.apply_rep s5 v13 v2 _ _ hinv5 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v8 h_v10 dropping h_v13 hinv5 s5 v13
  store_step with Store.apply_rep s6 v10 v14 _ _ hinv6 h64 h_v10 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v8 dropping h_v10 h_v14 hinv6 s6 v10 v14
  store_step with CtorSpec.eo_or.constant s7 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v8 h_v15 dropping hinv7 s7
  store_step with Store.apply_rep s8 v16 v8 _ _ hinv8 h64 h_v16 h_v8 (by ns_tac) (by ns_tac) as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v15 dropping h_v16 h_v8 hinv8 s8 v16 v8
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v15 h_v17 dropping hinv9 s9
  store_step with CtorSpec.eo_not.constant s10 hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v15 h_v17 h_v18 dropping hinv10 s10
  store_step with Store.apply_rep s11 v19 v2 _ _ hinv11 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v15 h_v17 h_v18 dropping h_v19 h_v2 hinv11 s11 v19 v2
  store_step with Store.apply_rep s12 v18 v20 _ _ hinv12 h64 h_v18 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v15 h_v17 dropping h_v18 h_v20 hinv12 s12 v18 v20
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v15 h_v17 h_v21 dropping hinv13 s13
  store_step with Store.apply_rep s14 v21 v22 _ _ hinv14 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v15 h_v17 dropping h_v21 h_v22 hinv14 s14 v21 v22
  store_step with Store.apply_rep s15 v17 v23 _ _ hinv15 h64 h_v17 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v15 dropping h_v17 h_v23 hinv15 s15 v17 v23
  store_step with Store.apply_rep s16 v15 v24 _ _ hinv16 h64 h_v15 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying dropping h_v15 h_v24 hinv16 s16 v15 v24
  case_done hinv17 hG with h_v25 in EoCases.__eo_prog_cnf_ite_neg2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_neg2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_neg2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_neg2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fneg2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_neg2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_neg2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_neg2
  unfold EoCases.__eo_prog_cnf_ite_neg2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_neg2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fneg2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fneg2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_neg2.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fneg2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fneg2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fneg2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_neg2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fneg2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg3.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg3.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg3.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg3.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_neg3.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_neg3.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_ite.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with Store.apply_rep s3 v11 v8 _ _ hinv3 h64 h_v11 h_v8 (by ns_tac) (by ns_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v10 dropping h_v11 h_v8 hinv3 s3 v11 v8
  store_step with Store.apply_rep s4 v12 v5 _ _ hinv4 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v10 dropping h_v12 hinv4 s4 v12
  store_step with Store.apply_rep s5 v13 v2 _ _ hinv5 h64 h_v13 h_v2 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v10 dropping h_v13 hinv5 s5 v13
  store_step with Store.apply_rep s6 v10 v14 _ _ hinv6 h64 h_v10 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v14 hinv6 s6 v10 v14
  store_step with CtorSpec.eo_or.constant s7 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v15 dropping hinv7 s7
  store_step with CtorSpec.eo_not.constant s8 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v15 h_v16 dropping hinv8 s8
  store_step with Store.apply_rep s9 v17 v5 _ _ hinv9 h64 h_v17 h_v5 (by ns_tac) (by ns_tac) as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v15 h_v16 dropping h_v17 h_v5 hinv9 s9 v17 v5
  store_step with Store.apply_rep s10 v16 v18 _ _ hinv10 h64 h_v16 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v15 dropping h_v16 h_v18 hinv10 s10 v16 v18
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v15 h_v19 dropping hinv11 s11
  store_step with CtorSpec.eo_not.constant s12 hinv12 h64 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 h_v15 h_v19 h_v20 dropping hinv12 s12
  store_step with Store.apply_rep s13 v21 v2 _ _ hinv13 h64 h_v21 h_v2 (by ns_tac) (by ns_tac) as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v15 h_v19 h_v20 dropping h_v2 h_v21 hinv13 s13 v2 v21
  store_step with Store.apply_rep s14 v20 v22 _ _ hinv14 h64 h_v20 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v15 h_v19 dropping h_v20 h_v22 hinv14 s14 v20 v22
  store_step with Store.literal_boolean_spec s15 false hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v15 h_v19 h_v23 dropping hinv15 s15
  store_step with Store.apply_rep s16 v23 v24 _ _ hinv16 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v15 h_v19 dropping h_v23 h_v24 hinv16 s16 v23 v24
  store_step with Store.apply_rep s17 v19 v25 _ _ hinv17 h64 h_v19 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v15 dropping h_v19 h_v25 hinv17 s17 v19 v25
  store_step with Store.apply_rep s18 v15 v26 _ _ hinv18 h64 h_v15 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying dropping h_v15 h_v26 hinv18 s18 v15 v26
  case_done hinv19 hG with h_v27 in EoCases.__eo_prog_cnf_ite_neg3.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_neg3`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_neg3.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_neg3.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_neg3.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_neg3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fneg3.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_neg3 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_neg3.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_neg3
  unfold EoCases.__eo_prog_cnf_ite_neg3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fneg3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_neg3 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fneg3.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fneg3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_neg3.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fneg3.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fneg3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fneg3 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_neg3 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fneg3_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos1.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos1.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_pos1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with CtorSpec.eo_ite.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping hinv3 s3
  store_step with Store.apply_rep s4 v12 v8 _ _ hinv4 h64 h_v12 h_v8 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_v12 hinv4 s4 v12
  store_step with Store.apply_rep s5 v13 v5 _ _ hinv5 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_v13 hinv5 s5 v13
  store_step with Store.apply_rep s6 v14 v2 _ _ hinv6 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v5 h_v8 h_v10 h_v11 dropping h_v14 h_v2 hinv6 s6 v14 v2
  store_step with Store.apply_rep s7 v11 v15 _ _ hinv7 h64 h_v11 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v5 h_v8 h_v10 dropping h_v11 h_v15 hinv7 s7 v11 v15
  store_step with Store.apply_rep s8 v10 v16 _ _ hinv8 h64 h_v10 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v16 hinv8 s8 v10 v16
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v5 h_v8 h_v17 dropping hinv9 s9
  store_step with CtorSpec.eo_not.constant s10 hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v5 h_v8 h_v17 h_v18 dropping hinv10 s10
  store_step with Store.apply_rep s11 v19 v8 _ _ hinv11 h64 h_v19 h_v8 (by ns_tac) (by ns_tac) as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v5 h_v17 h_v18 dropping h_v19 h_v8 hinv11 s11 v19 v8
  store_step with Store.apply_rep s12 v18 v20 _ _ hinv12 h64 h_v18 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v5 h_v17 dropping h_v18 h_v20 hinv12 s12 v18 v20
  store_step with CtorSpec.eo_or.constant s13 hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v5 h_v17 h_v21 dropping hinv13 s13
  store_step with Store.apply_rep s14 v22 v5 _ _ hinv14 h64 h_v22 h_v5 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v17 h_v21 dropping h_v22 h_v5 hinv14 s14 v22 v5
  store_step with Store.literal_boolean_spec s15 false hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v17 h_v21 h_v23 dropping hinv15 s15
  store_step with Store.apply_rep s16 v23 v24 _ _ hinv16 h64 h_v23 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v17 h_v21 dropping h_v23 h_v24 hinv16 s16 v23 v24
  store_step with Store.apply_rep s17 v21 v25 _ _ hinv17 h64 h_v21 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s18, hinv18, h_v26⟩ growing hG carrying h_v17 dropping h_v21 h_v25 hinv17 s17 v21 v25
  store_step with Store.apply_rep s18 v17 v26 _ _ hinv18 h64 h_v17 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s19, hinv19, h_v27⟩ growing hG carrying dropping h_v17 h_v26 hinv18 s18 v17 v26
  case_done hinv19 hG with h_v27 in EoCases.__eo_prog_cnf_ite_pos1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_pos1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_pos1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_pos1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fpos1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_pos1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_pos1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_pos1
  unfold EoCases.__eo_prog_cnf_ite_pos1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_pos1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fpos1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fpos1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_pos1.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fpos1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fpos1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fpos1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_pos1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fpos1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos2.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos2.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_pos2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with CtorSpec.eo_ite.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping hinv3 s3
  store_step with Store.apply_rep s4 v12 v8 _ _ hinv4 h64 h_v12 h_v8 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_v12 hinv4 s4 v12
  store_step with Store.apply_rep s5 v13 v5 _ _ hinv5 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v8 h_v10 h_v11 dropping h_v13 h_v5 hinv5 s5 v13 v5
  store_step with Store.apply_rep s6 v14 v2 _ _ hinv6 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v8 h_v10 h_v11 dropping h_v14 hinv6 s6 v14
  store_step with Store.apply_rep s7 v11 v15 _ _ hinv7 h64 h_v11 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v8 h_v10 dropping h_v11 h_v15 hinv7 s7 v11 v15
  store_step with Store.apply_rep s8 v10 v16 _ _ hinv8 h64 h_v10 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v8 dropping h_v10 h_v16 hinv8 s8 v10 v16
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v8 h_v17 dropping hinv9 s9
  store_step with Store.apply_rep s10 v18 v8 _ _ hinv10 h64 h_v18 h_v8 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v17 dropping h_v18 h_v8 hinv10 s10 v18 v8
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v17 h_v19 dropping hinv11 s11
  store_step with Store.apply_rep s12 v20 v2 _ _ hinv12 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v17 h_v19 dropping h_v2 h_v20 hinv12 s12 v2 v20
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v17 h_v19 h_v21 dropping hinv13 s13
  store_step with Store.apply_rep s14 v21 v22 _ _ hinv14 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v17 h_v19 dropping h_v21 h_v22 hinv14 s14 v21 v22
  store_step with Store.apply_rep s15 v19 v23 _ _ hinv15 h64 h_v19 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v17 dropping h_v19 h_v23 hinv15 s15 v19 v23
  store_step with Store.apply_rep s16 v17 v24 _ _ hinv16 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying dropping h_v17 h_v24 hinv16 s16 v17 v24
  case_done hinv17 hG with h_v25 in EoCases.__eo_prog_cnf_ite_pos2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_pos2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_pos2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_pos2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fpos2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_pos2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_pos2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_pos2
  unfold EoCases.__eo_prog_cnf_ite_pos2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_pos2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fpos2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fpos2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_pos2.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fpos2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fpos2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fpos2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_pos2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fpos2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos3.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos3.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos3.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos3.case_0
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_ite_pos3.case_0
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_ite_pos3.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  store_step with CtorSpec.eo_ite.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping hinv3 s3
  store_step with Store.apply_rep s4 v12 v8 _ _ hinv4 h64 h_v12 h_v8 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v10 h_v11 dropping h_v12 h_v8 hinv4 s4 v12 v8
  store_step with Store.apply_rep s5 v13 v5 _ _ hinv5 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v10 h_v11 dropping h_v13 hinv5 s5 v13
  store_step with Store.apply_rep s6 v14 v2 _ _ hinv6 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v10 h_v11 dropping h_v14 hinv6 s6 v14
  store_step with Store.apply_rep s7 v11 v15 _ _ hinv7 h64 h_v11 h_v15 (by ns_tac) (by ns_tac) as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v10 dropping h_v11 h_v15 hinv7 s7 v11 v15
  store_step with Store.apply_rep s8 v10 v16 _ _ hinv8 h64 h_v10 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v16 hinv8 s8 v10 v16
  store_step with CtorSpec.eo_or.constant s9 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v17 dropping hinv9 s9
  store_step with Store.apply_rep s10 v18 v5 _ _ hinv10 h64 h_v18 h_v5 (by ns_tac) (by ns_tac) as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v17 dropping h_v18 h_v5 hinv10 s10 v18 v5
  store_step with CtorSpec.eo_or.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v17 h_v19 dropping hinv11 s11
  store_step with Store.apply_rep s12 v20 v2 _ _ hinv12 h64 h_v20 h_v2 (by ns_tac) (by ns_tac) as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v17 h_v19 dropping h_v2 h_v20 hinv12 s12 v2 v20
  store_step with Store.literal_boolean_spec s13 false hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v17 h_v19 h_v21 dropping hinv13 s13
  store_step with Store.apply_rep s14 v21 v22 _ _ hinv14 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v17 h_v19 dropping h_v21 h_v22 hinv14 s14 v21 v22
  store_step with Store.apply_rep s15 v19 v23 _ _ hinv15 h64 h_v19 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v17 dropping h_v19 h_v23 hinv15 s15 v19 v23
  store_step with Store.apply_rep s16 v17 v24 _ _ hinv16 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying dropping h_v17 h_v24 hinv16 s16 v17 v24
  case_done hinv17 hG with h_v25 in EoCases.__eo_prog_cnf_ite_pos3.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 0 of `$eo_prog_cnf_ite_pos3`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_ite_pos3.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_ite_pos3.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_ite_pos3.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_ite_pos3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fite_5fpos3.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_ite_pos3 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_ite_pos3.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_ite_pos3
  unfold EoCases.__eo_prog_cnf_ite_pos3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fite_5fpos3 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_ite_pos3 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fite_5fpos3.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fite_5fpos3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_ite_pos3.case_0

theorem eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fite_5fpos3.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fite_5fpos3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fite_5fpos3 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_ite_pos3 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fite_5fpos3_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5for_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5for_5fneg s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_or_neg.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_or_neg.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5for_5fneg
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with Store.apply_rep s1 v0 a0 _ _ hinv1 h64 h_v0 h_a0 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 dropping h_v0 hinv1 s1 v0
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_not.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v1 h_v2 dropping hinv3 s3
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v1 h_v2 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s5 e_v5 (by rw [he_v5]; rfl) h_v4 h_a0 h_a1 hinv5 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v1 h_v2 h_v3 dropping h_a0 h_a1 h_v4 he_v5 hinv5 e_v5 s5 v4
  store_step with Store.apply_mk_rep s6 v3 v5 _ _ hinv6 h64 h_v3 h_v5 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v1 h_v2 dropping h_v3 h_v5 hinv6 s6 v3 v5
  store_step with Store.apply_mk_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v1 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.literal_boolean_spec s8 false hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v1 h_v7 dropping hinv8 s8
  store_step with Store.apply_mk_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v1 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with Store.apply_mk_rep s10 v1 v9 _ _ hinv10 h64 h_v1 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v1 h_v9 hinv10 s10 v1 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_cnf_or_neg.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_cnf_or_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5for_5fneg.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_cnf_or_neg x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_or_neg.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_or_neg
  unfold EoCases.__eo_prog_cnf_or_neg.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5for_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fcnf_5for_5fneg s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_or_neg x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5for_5fneg.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fcnf_5for_5fneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fcnf_5for_5fneg_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_cnf_or_neg.case_0

theorem eo__24eo_5fprog_5fcnf_5for_5fneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5for_5fneg.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fcnf_5for_5fneg
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5for_5fneg s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_cnf_or_neg x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5for_5fneg_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5for_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5for_5fpos s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_or_pos.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_or_pos.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5for_5fpos
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with CtorSpec.eo_not.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v0 v2 _ _ hinv3 h64 h_v0 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v0 h_v2 hinv3 s3 v0 v2
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_a0 h_v3 hinv4 s4 v3
  case_done hinv5 hG with h_v4 in EoCases.__eo_prog_cnf_or_pos.case_0 using hn_a0

/-- logos's `__eo_prog_cnf_or_pos` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5for_5fpos.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_or_pos x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_or_pos.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_or_pos
  unfold EoCases.__eo_prog_cnf_or_pos.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5for_5fpos_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5for_5fpos s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_or_pos x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5for_5fpos.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5for_5fpos
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fcnf_5for_5fpos_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_or_pos.case_0

theorem eo__24eo_5fprog_5fcnf_5for_5fpos_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5for_5fpos.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5for_5fpos
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5for_5fpos s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_or_pos x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5for_5fpos_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_neg1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_neg1.case_0
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_xor_neg1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_xor.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with CtorSpec.eo_not.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v11 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v13 v5 _ _ hinv8 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v11 h_v12 dropping h_v13 h_v5 hinv8 s8 v13 v5
  store_step with Store.apply_rep s9 v12 v14 _ _ hinv9 h64 h_v12 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v11 dropping h_v12 h_v14 hinv9 s9 v12 v14
  store_step with CtorSpec.eo_or.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v11 h_v15 dropping hinv10 s10
  store_step with Store.apply_rep s11 v16 v2 _ _ hinv11 h64 h_v16 h_v2 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v11 h_v15 dropping h_v16 h_v2 hinv11 s11 v16 v2
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v11 h_v15 h_v17 dropping hinv12 s12
  store_step with Store.apply_rep s13 v17 v18 _ _ hinv13 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v11 h_v15 dropping h_v17 h_v18 hinv13 s13 v17 v18
  store_step with Store.apply_rep s14 v15 v19 _ _ hinv14 h64 h_v15 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v11 dropping h_v15 h_v19 hinv14 s14 v15 v19
  store_step with Store.apply_rep s15 v11 v20 _ _ hinv15 h64 h_v11 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying dropping h_v11 h_v20 hinv15 s15 v11 v20
  case_done hinv16 hG with h_v21 in EoCases.__eo_prog_cnf_xor_neg1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_xor_neg1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_neg1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_neg1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_xor_neg1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_xor_neg1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fxor_5fneg1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_xor_neg1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_xor_neg1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_xor_neg1
  unfold EoCases.__eo_prog_cnf_xor_neg1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fxor_5fneg1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_xor_neg1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fxor_5fneg1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fxor_5fneg1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_xor_neg1.case_0

theorem eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fxor_5fneg1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fxor_5fneg1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fxor_5fneg1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_xor_neg1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fxor_5fneg1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_neg2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_neg2.case_0
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_xor_neg2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_xor.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v8 v5 _ _ hinv3 h64 h_v8 h_v5 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v7 v10 _ _ hinv5 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v7 hinv5 s5 v10 v7
  store_step with CtorSpec.eo_or.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v12 v5 _ _ hinv7 h64 h_v12 h_v5 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v11 dropping h_v12 h_v5 hinv7 s7 v12 v5
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v11 h_v13 dropping hinv8 s8
  store_step with CtorSpec.eo_not.constant s9 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v11 h_v13 h_v14 dropping hinv9 s9
  store_step with Store.apply_rep s10 v15 v2 _ _ hinv10 h64 h_v15 h_v2 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v11 h_v13 h_v14 dropping h_v15 h_v2 hinv10 s10 v15 v2
  store_step with Store.apply_rep s11 v14 v16 _ _ hinv11 h64 h_v14 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v11 h_v13 dropping h_v14 h_v16 hinv11 s11 v14 v16
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v11 h_v13 h_v17 dropping hinv12 s12
  store_step with Store.apply_rep s13 v17 v18 _ _ hinv13 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v11 h_v13 dropping h_v17 h_v18 hinv13 s13 v17 v18
  store_step with Store.apply_rep s14 v13 v19 _ _ hinv14 h64 h_v13 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v11 dropping h_v13 h_v19 hinv14 s14 v13 v19
  store_step with Store.apply_rep s15 v11 v20 _ _ hinv15 h64 h_v11 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying dropping h_v11 h_v20 hinv15 s15 v11 v20
  case_done hinv16 hG with h_v21 in EoCases.__eo_prog_cnf_xor_neg2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_xor_neg2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_neg2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_neg2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_xor_neg2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_xor_neg2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fxor_5fneg2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_xor_neg2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_xor_neg2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_xor_neg2
  unfold EoCases.__eo_prog_cnf_xor_neg2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fxor_5fneg2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_xor_neg2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fxor_5fneg2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fxor_5fneg2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_xor_neg2.case_0

theorem eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fxor_5fneg2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fxor_5fneg2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fxor_5fneg2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_xor_neg2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fxor_5fneg2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_pos1.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_pos1.case_0
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_xor_pos1.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo_xor.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv8 s8
  store_step with Store.apply_rep s9 v14 v5 _ _ hinv9 h64 h_v14 h_v5 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v5 hinv9 s9 v14 v5
  store_step with CtorSpec.eo_or.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v13 h_v15 dropping hinv10 s10
  store_step with Store.apply_rep s11 v16 v2 _ _ hinv11 h64 h_v16 h_v2 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v13 h_v15 dropping h_v16 h_v2 hinv11 s11 v16 v2
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v13 h_v15 h_v17 dropping hinv12 s12
  store_step with Store.apply_rep s13 v17 v18 _ _ hinv13 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v13 h_v15 dropping h_v17 h_v18 hinv13 s13 v17 v18
  store_step with Store.apply_rep s14 v15 v19 _ _ hinv14 h64 h_v15 h_v19 (by ns_tac) (by ns_tac) as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v13 dropping h_v15 h_v19 hinv14 s14 v15 v19
  store_step with Store.apply_rep s15 v13 v20 _ _ hinv15 h64 h_v13 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying dropping h_v13 h_v20 hinv15 s15 v13 v20
  case_done hinv16 hG with h_v21 in EoCases.__eo_prog_cnf_xor_pos1.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_xor_pos1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_pos1.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_pos1.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_xor_pos1.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_xor_pos1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fxor_5fpos1.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_xor_pos1 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_xor_pos1.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_xor_pos1
  unfold EoCases.__eo_prog_cnf_xor_pos1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fxor_5fpos1 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_xor_pos1 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fxor_5fpos1.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fxor_5fpos1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_xor_pos1.case_0

theorem eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fxor_5fpos1.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fxor_5fpos1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fxor_5fpos1 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_xor_pos1 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fxor_5fpos1_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_pos2.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_cnf_xor_pos2.case_0
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_cnf_xor_pos2.case_0
  store_step with CtorSpec.eo_or.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_not.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo_xor.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 hinv4 s4 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v10 hinv5 s5 v10
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with Store.apply_rep s7 v7 v12 _ _ hinv7 h64 h_v7 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v7 hinv7 s7 v12 v7
  store_step with CtorSpec.eo_or.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping hinv8 s8
  store_step with CtorSpec.eo_not.constant s9 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v13 h_v14 dropping hinv9 s9
  store_step with Store.apply_rep s10 v15 v5 _ _ hinv10 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v13 h_v14 dropping h_v15 h_v5 hinv10 s10 v15 v5
  store_step with Store.apply_rep s11 v14 v16 _ _ hinv11 h64 h_v14 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v13 dropping h_v14 h_v16 hinv11 s11 v14 v16
  store_step with CtorSpec.eo_or.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v13 h_v17 dropping hinv12 s12
  store_step with CtorSpec.eo_not.constant s13 hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v13 h_v17 h_v18 dropping hinv13 s13
  store_step with Store.apply_rep s14 v19 v2 _ _ hinv14 h64 h_v19 h_v2 (by ns_tac) (by ns_tac) as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v13 h_v17 h_v18 dropping h_v19 h_v2 hinv14 s14 v19 v2
  store_step with Store.apply_rep s15 v18 v20 _ _ hinv15 h64 h_v18 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v13 h_v17 dropping h_v18 h_v20 hinv15 s15 v18 v20
  store_step with Store.literal_boolean_spec s16 false hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v13 h_v17 h_v21 dropping hinv16 s16
  store_step with Store.apply_rep s17 v21 v22 _ _ hinv17 h64 h_v21 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v13 h_v17 dropping h_v21 h_v22 hinv17 s17 v21 v22
  store_step with Store.apply_rep s18 v17 v23 _ _ hinv18 h64 h_v17 h_v23 (by ns_tac) (by ns_tac) as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v13 dropping h_v17 h_v23 hinv18 s18 v17 v23
  store_step with Store.apply_rep s19 v13 v24 _ _ hinv19 h64 h_v13 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying dropping h_v13 h_v24 hinv19 s19 v13 v24
  case_done hinv20 hG with h_v25 in EoCases.__eo_prog_cnf_xor_pos2.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$eo_prog_cnf_xor_pos2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_cnf_xor_pos2.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_cnf_xor_pos2.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_cnf_xor_pos2.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_cnf_xor_pos2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fcnf_5fxor_5fpos2.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_cnf_xor_pos2 x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_cnf_xor_pos2.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_cnf_xor_pos2
  unfold EoCases.__eo_prog_cnf_xor_pos2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fcnf_5fxor_5fpos2 s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_cnf_xor_pos2 x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fcnf_5fxor_5fpos2.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fcnf_5fxor_5fpos2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_cnf_xor_pos2.case_0

theorem eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fcnf_5fxor_5fpos2.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fcnf_5fxor_5fpos2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fcnf_5fxor_5fpos2 s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_cnf_xor_pos2 x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fcnf_5fxor_5fpos2_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
