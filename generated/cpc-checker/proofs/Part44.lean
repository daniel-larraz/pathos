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

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_find_base.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_find_base.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v20 as ⟨v23, v24, x_v23, x_v24, h_v23, h_v24, hn_v23, hn_v24⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2eindexof.constant s2 hinv2 h64 as ⟨v25, s3, hinv3, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v18 h_v21 h_v23 h_v24 dropping h_v13 h_v14 h_v15 h_v17 h_v20 hinv2 s2 v13 v14 v15 v17 v20
  pat_same v23 v25 with h_v23 h_v25 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v24 a0 with h_v24 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v21 a1 with h_v21 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v18 dropping h_v21 h_v23 h_v24 h_v25 hinv3 s3 v21 v23 v24 v25
  pat_same v18 v26 with h_v18 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v27, s5, hinv5, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v18 h_v26 hinv4 s4 v18 v26
  pat_same v11 v27 with h_v11 h_v27 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v28, s6, hinv6, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v27 hinv5 s5 v11 v27
  pat_same v4 v28 with h_v4 h_v28 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v30, x_v30, h_v30⟩ else hinv6 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v30 as ⟨v32, v33, x_v32, x_v33, h_v32, h_v33, hn_v32, hn_v33⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v33 h_v35 h_v36 dropping h_a6 h_v28 h_v30 h_v32 h_v4 hinv6 s6 v28 v30 v32 v4
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v36 a3 with h_v36 h_a3 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v33 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v47, s8, hinv8, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v40 h_v43 h_v45 h_v46 dropping h_v33 h_v35 h_v36 h_v37 h_v39 h_v42 hinv7 s7 v33 v35 v36 v37 v39 v42
  pat_same v45 v47 with h_v45 h_v47 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v46 a0 with h_v46 h_a0 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v48, s9, hinv9, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v40 h_v43 dropping h_v45 h_v46 h_v47 hinv8 s8 v45 v46 v47
  pat_same v43 v48 with h_v43 h_v48 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v40 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2eindexof.constant s9 hinv9 h64 as ⟨v58, s10, hinv10, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v51 h_v54 h_v56 h_v57 dropping h_v40 h_v43 h_v48 h_v50 h_v53 hinv9 s9 v40 v43 v48 v50 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v57 a0 with h_v57 h_a0 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v54 a1 with h_v54 h_a1 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v59, s11, hinv11, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v51 dropping h_v54 h_v56 h_v57 h_v58 hinv10 s10 v54 v56 v57 v58
  pat_same v51 v59 with h_v51 h_v59 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v61, x_v61, h_v61⟩ else hinv11 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v61 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v63 as ⟨v66, v67, x_v66, x_v67, h_v66, h_v67, hn_v66, hn_v67⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v68, s12, hinv12, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v64 h_v66 h_v67 dropping h_a7 h_v51 h_v59 h_v61 h_v63 hinv11 s11 v51 v59 v61 v63
  pat_same v66 v68 with h_v66 h_v68 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v67 a4 with h_v67 h_a4 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v64 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v70 as ⟨v73, v74, x_v73, x_v74, h_v73, h_v74, hn_v73, hn_v74⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v73 as ⟨v76, v77, x_v76, x_v77, h_v76, h_v77, hn_v76, hn_v77⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s12 hinv12 h64 as ⟨v78, s13, hinv13, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v74 h_v76 h_v77 dropping h_v64 h_v66 h_v67 h_v68 h_v70 h_v73 hinv12 s12 v64 v66 v67 v68 v70 v73
  pat_same v76 v78 with h_v76 h_v78 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v77 a0 with h_v77 h_a0 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v74 as ⟨v80, v81, x_v80, x_v81, h_v80, h_v81, hn_v80, hn_v81⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v80 as ⟨v83, v84, x_v83, x_v84, h_v83, h_v84, hn_v83, hn_v84⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__2b.constant s13 hinv13 h64 as ⟨v85, s14, hinv14, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v81 h_v83 h_v84 dropping h_v74 h_v76 h_v77 h_v78 h_v80 hinv13 s13 v74 v76 v77 v78 v80
  pat_same v83 v85 with h_v83 h_v85 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v84 as ⟨v87, v88, x_v87, x_v88, h_v87, h_v88, hn_v87, hn_v88⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v87 as ⟨v90, v91, x_v90, x_v91, h_v90, h_v91, hn_v90, hn_v91⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v90 as ⟨v93, v94, x_v93, x_v94, h_v93, h_v94, hn_v93, hn_v94⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2eindexof.constant s14 hinv14 h64 as ⟨v95, s15, hinv15, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v81 h_v88 h_v91 h_v93 h_v94 dropping h_v83 h_v84 h_v85 h_v87 h_v90 hinv14 s14 v83 v84 v85 v87 v90
  pat_same v93 v95 with h_v93 h_v95 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v94 a0 with h_v94 h_a0 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v91 a1 with h_v91 h_a1 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s15 0#u32 (0) (by rfl) hinv15 h64 as ⟨v96, s16, hinv16, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v81 h_v88 dropping h_v91 h_v93 h_v94 h_v95 hinv15 s15 v91 v93 v94 v95
  pat_same v88 v96 with h_v88 h_v96 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v81 as ⟨v98, v99, x_v98, x_v99, h_v98, h_v99, hn_v98, hn_v99⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v98 as ⟨v101, v102, x_v101, x_v102, h_v101, h_v102, hn_v101, hn_v102⟩ using hinv16 else hinv16 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__2b.constant s16 hinv16 h64 as ⟨v103, s17, hinv17, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v99 h_v101 h_v102 dropping h_v81 h_v88 h_v96 h_v98 hinv16 s16 v81 v88 v96 v98
  pat_same v101 v103 with h_v101 h_v103 using hinv17 else hinv17 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v102 as ⟨v105, v106, x_v105, x_v106, h_v105, h_v106, hn_v105, hn_v106⟩ using hinv17 else hinv17 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2elen.constant s17 hinv17 h64 as ⟨v107, s18, hinv18, h_v107⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v99 h_v105 h_v106 dropping h_v101 h_v102 h_v103 hinv17 s17 v101 v102 v103
  pat_same v105 v107 with h_v105 h_v107 using hinv18 else hinv18 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v106 a1 with h_v106 h_a1 using hinv18 else hinv18 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by rfl) hinv18 h64 as ⟨v108, s19, hinv19, h_v108⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v71 h_v99 dropping h_v105 h_v106 h_v107 hinv18 s18 v105 v106 v107
  pat_same v99 v108 with h_v99 h_v108 using hinv19 else hinv19 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_unapply h_v71 as ⟨v110, v111, x_v110, x_v111, h_v110, h_v111, hn_v110, hn_v111⟩ using hinv19 else hinv19 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo_str_2elen.constant s19 hinv19 h64 as ⟨v112, s20, hinv20, h_v112⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v110 h_v111 dropping h_v108 h_v71 h_v99 hinv19 s19 v108 v71 v99
  pat_same v110 v112 with h_v110 h_v112 using hinv20 else hinv20 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  pat_same v111 a0 with h_v111 h_a0 using hinv20 else hinv20 hG in EoCases.__eo_prog_str_replace_find_base.case_0
  store_step with CtorSpec.eo__3d.constant s20 hinv20 h64 as ⟨v113, s21, hinv21, h_v113⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v110 h_v111 h_v112 hinv20 s20 v110 v111 v112
  store_step with CtorSpec.eo_str_2ereplace.constant s21 hinv21 h64 as ⟨v114, s22, hinv22, h_v114⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v113 dropping hinv21 s21
  store_step with Store.apply_rep s22 v114 a0 _ _ hinv22 h64 h_v114 h_a0 (by ns_tac) (by ns_tac) as ⟨v115, s23, hinv23, h_v115⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v113 dropping h_a0 h_v114 hinv22 s22 v114
  store_step with Store.apply_rep s23 v115 a1 _ _ hinv23 h64 h_v115 h_a1 (by ns_tac) (by ns_tac) as ⟨v116, s24, hinv24, h_v116⟩ growing hG carrying h_a2 h_a3 h_a4 h_v113 dropping h_a1 h_v115 hinv23 s23 v115
  store_step with Store.apply_rep s24 v116 a2 _ _ hinv24 h64 h_v116 h_a2 (by ns_tac) (by ns_tac) as ⟨v117, s25, hinv25, h_v117⟩ growing hG carrying h_a2 h_a3 h_a4 h_v113 dropping h_v116 hinv24 s24 v116
  store_step with Store.apply_rep s25 v113 v117 _ _ hinv25 h64 h_v113 h_v117 (by ns_tac) (by ns_tac) as ⟨v118, s26, hinv26, h_v118⟩ growing hG carrying h_a2 h_a3 h_a4 dropping h_v113 h_v117 hinv25 s25 v113 v117
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v119, s27, hinv27, h_v119⟩ growing hG carrying h_a2 h_a3 h_a4 h_v118 dropping hinv26 s26
  store_step with Store.apply_rep s27 v119 a3 _ _ hinv27 h64 h_v119 h_a3 (by ns_tac) (by ns_tac) as ⟨v120, s28, hinv28, h_v120⟩ growing hG carrying h_a2 h_a3 h_a4 h_v118 dropping h_v119 hinv27 s27 v119
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v121, s29, hinv29, h_v121⟩ growing hG carrying h_a2 h_a3 h_a4 h_v118 h_v120 dropping hinv28 s28
  store_step with Store.apply_rep s29 v121 a2 _ _ hinv29 h64 h_v121 h_a2 (by ns_tac) (by ns_tac) as ⟨v122, s30, hinv30, h_v122⟩ growing hG carrying h_a3 h_a4 h_v118 h_v120 dropping h_a2 h_v121 hinv29 s29 v121
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s30 hinv30 h64 as ⟨v123, s31, hinv31, h_v123⟩ growing hG carrying h_a3 h_a4 h_v118 h_v120 h_v122 dropping hinv30 s30
  store_step with Store.apply_rep s31 v123 a4 _ _ hinv31 h64 h_v123 h_a4 (by ns_tac) (by ns_tac) as ⟨v124, s32, hinv32, h_v124⟩ growing hG carrying h_a3 h_v118 h_v120 h_v122 dropping h_a4 h_v123 hinv31 s31 v123
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v125, s33, hinv33, h_v125⟩ growing hG carrying h_a3 h_v118 h_v120 h_v122 h_v124 dropping hinv32 s32
  store_step with ih.eo__24eo_5ftypeof s33 a3 _ hinv33 h64 (hG.rem hrem) h_a3 as ⟨v126, s34, hinv34, h_v126⟩ growing hG carrying h_v118 h_v120 h_v122 h_v124 h_v125 dropping h_a3 hinv33 s33
  store_step with ih.eo__24eo_5fnil s34 v125 v126 _ _ hinv34 h64 (hG.rem hrem) h_v125 h_v126 as ⟨v127, s35, hinv35, h_v127⟩ growing hG carrying h_v118 h_v120 h_v122 h_v124 dropping h_v125 h_v126 hinv34 s34 v125 v126
  store_step with Store.apply_mk_rep s35 v124 v127 _ _ hinv35 h64 h_v124 h_v127 as ⟨v128, s36, hinv36, h_v128⟩ growing hG carrying h_v118 h_v120 h_v122 dropping h_v124 h_v127 hinv35 s35 v124 v127
  store_step with Store.apply_mk_rep s36 v122 v128 _ _ hinv36 h64 h_v122 h_v128 as ⟨v129, s37, hinv37, h_v129⟩ growing hG carrying h_v118 h_v120 dropping h_v122 h_v128 hinv36 s36 v122 v128
  store_step with Store.apply_mk_rep s37 v120 v129 _ _ hinv37 h64 h_v120 h_v129 as ⟨v130, s38, hinv38, h_v130⟩ growing hG carrying h_v118 dropping h_v120 h_v129 hinv37 s37 v120 v129
  store_step with Store.apply_mk_rep s38 v118 v130 _ _ hinv38 h64 h_v118 h_v130 as ⟨v131, s39, hinv39, h_v131⟩ growing hG carrying dropping h_v118 h_v130 hinv38 s38 v118 v130
  case_done hinv39 hG with h_v131 in EoCases.__eo_prog_str_replace_find_base.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v23 hn_v24 hn_v32 hn_v33 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v45 hn_v46 hn_v50 hn_v51 hn_v53 hn_v54 hn_v56 hn_v57 hn_v63 hn_v64 hn_v66 hn_v67 hn_v70 hn_v71 hn_v73 hn_v74 hn_v76 hn_v77 hn_v80 hn_v81 hn_v83 hn_v84 hn_v87 hn_v88 hn_v90 hn_v91 hn_v93 hn_v94 hn_v98 hn_v99 hn_v101 hn_v102 hn_v105 hn_v106 hn_v110 hn_v111

/-- Case 0 of `$eo_prog_str-replace-find-base`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_find_base.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_find_base.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_replace_find_base` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_replace_find_base x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_find_base.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_find_base
  unfold EoCases.__eo_prog_str_replace_find_base.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_find_base x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_replace_find_base.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_find_base x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dbase_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_find_pre.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_find_pre.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a3 _ _ hinv5 h64 h_v4 h_a3 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v2 dropping h_v4 hinv5 s5 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s6 e_v6 (by rw [he_v6]; rfl) h_v2 h_a2 h_v5 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 h_v5 he_v6 hinv6 e_v6 s6 v2 v5
  store_step with Store.apply_mk_rep s7 v1 v6 _ _ hinv7 h64 h_v1 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 h_v6 hinv7 s7 v1 v6
  store_step with Store.apply_mk_rep s8 v7 a0 _ _ hinv8 h64 h_v7 h_a0 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v7 hinv8 s8 v7
  store_step with Store.apply_mk_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v8 hinv9 s9 v8
  store_step with Store.apply_mk_rep s10 v0 v9 _ _ hinv10 h64 h_v0 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v0 h_v9 hinv10 s10 v0 v9
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2ereplace.constant s13 hinv13 h64 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 dropping hinv13 s13
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s16 hinv16 h64 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 dropping hinv16 s16
  store_step with Store.apply_rep s17 v16 a0 _ _ hinv17 h64 h_v16 h_a0 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 dropping h_v16 hinv17 s17 v16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v17 dropping hinv18 s18
  store_step with ih.eo__24eo_5ftypeof s19 a2 _ hinv19 h64 (hG.rem hrem) h_a2 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v17 h_v18 dropping hinv19 s19
  store_step with ih.eo__24eo_5fnil s20 v18 v19 _ _ hinv20 h64 (hG.rem hrem) h_v18 h_v19 as ⟨v20, s21, hinv21, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v17 dropping h_v18 h_v19 hinv20 s20 v18 v19
  store_step with Store.apply_mk_rep s21 v17 v20 _ _ hinv21 h64 h_v17 h_v20 as ⟨v21, s22, hinv22, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 dropping h_v17 h_v20 hinv21 s21 v17 v20
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s22 e_v22 (by rw [he_v22]; rfl) h_v15 h_a2 h_v21 hinv22 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v22, s23, hinv23, h_v22⟩ growing hG carrying h_a0 h_a1 h_a3 h_v10 h_v11 h_v12 h_v13 h_v14 dropping h_a2 h_v15 h_v21 he_v22 hinv22 e_v22 s22 v15 v21
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s23 e_v23 (by rw [he_v23]; rfl) h_v14 h_v22 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v23, s24, hinv24, h_v23⟩ growing hG carrying h_a0 h_a1 h_a3 h_v10 h_v11 h_v12 h_v13 dropping h_v14 h_v22 he_v23 hinv23 e_v23 s23 v14 v22
  store_step with Store.apply_mk_rep s24 v13 v23 _ _ hinv24 h64 h_v13 h_v23 as ⟨v24, s25, hinv25, h_v24⟩ growing hG carrying h_a0 h_a1 h_a3 h_v10 h_v11 h_v12 dropping h_v13 h_v23 hinv24 s24 v13 v23
  store_step with Store.apply_mk_rep s25 v24 a0 _ _ hinv25 h64 h_v24 h_a0 as ⟨v25, s26, hinv26, h_v25⟩ growing hG carrying h_a1 h_a3 h_v10 h_v11 h_v12 dropping h_a0 h_v24 hinv25 s25 v24
  store_step with Store.apply_mk_rep s26 v25 a1 _ _ hinv26 h64 h_v25 h_a1 as ⟨v26, s27, hinv27, h_v26⟩ growing hG carrying h_a3 h_v10 h_v11 h_v12 dropping h_a1 h_v25 hinv26 s26 v25
  store_step with Store.apply_mk_rep s27 v12 v26 _ _ hinv27 h64 h_v12 h_v26 as ⟨v27, s28, hinv28, h_v27⟩ growing hG carrying h_a3 h_v10 h_v11 dropping h_v12 h_v26 hinv27 s27 v12 v26
  store_step with Store.apply_mk_rep s28 v27 a3 _ _ hinv28 h64 h_v27 h_a3 as ⟨v28, s29, hinv29, h_v28⟩ growing hG carrying h_v10 h_v11 dropping h_a3 h_v27 hinv28 s28 v27
  step as ⟨e_v29, he_v29⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s29 e_v29 (by rw [he_v29]; rfl) h_v11 h_v28 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v29, s30, hinv30, h_v29⟩ growing hG carrying h_v10 dropping h_v11 h_v28 he_v29 hinv29 e_v29 s29 v11 v28
  store_step with Store.apply_mk_rep s30 v10 v29 _ _ hinv30 h64 h_v10 h_v29 as ⟨v30, s31, hinv31, h_v30⟩ growing hG carrying dropping h_v10 h_v29 hinv30 s30 v10 v29
  case_done hinv31 hG with h_v30 in EoCases.__eo_prog_str_replace_find_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_replace_find_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_replace_find_pre x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_find_pre.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_find_pre
  unfold EoCases.__eo_prog_str_replace_find_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_find_pre x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_replace_find_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_find_pre x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2did_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2did s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_id.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_id.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2did
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_v0 dropping h_a1 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a0 _ _ hinv6 h64 h_v5 h_a0 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a0 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_str_replace_id.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_replace_id` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2did.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_replace_id x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_id.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_id
  unfold EoCases.__eo_prog_str_replace_id.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2did_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2did s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_id x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2did.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2did
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2did_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_replace_id.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2did_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2did.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dreplace_2did
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2did s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_id x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2did_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v6 h_v7 dropping h_a3 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_same v14 a0 with h_v14 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v4 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v4 v16 with h_v4 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_no_contains.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 dropping h_v16 h_v4 hinv3 s3 v16 v4
  store_step with CtorSpec.eo_str_2ereplace.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping hinv4 s4
  store_step with Store.apply_rep s5 v18 a0 _ _ hinv5 h64 h_v18 h_a0 (by ns_tac) (by ns_tac) as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v17 dropping h_v18 hinv5 s5 v18
  store_step with Store.apply_rep s6 v19 a1 _ _ hinv6 h64 h_v19 h_a1 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a0 h_a2 h_v17 dropping h_a1 h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a2 _ _ hinv7 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a0 h_v17 dropping h_a2 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v17 v21 _ _ hinv8 h64 h_v17 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a0 dropping h_v17 h_v21 hinv8 s8 v17 v21
  store_step with Store.apply_rep s9 v22 a0 _ _ hinv9 h64 h_v22 h_a0 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying dropping h_a0 h_v22 hinv9 s9 v22
  case_done hinv10 hG with h_v23 in EoCases.__eo_prog_str_replace_no_contains.case_0 using hn_a0 hn_a1 hn_a2 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- Case 0 of `$eo_prog_str-replace-no-contains`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_no_contains.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s a0 a1 a2 a3 = case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s a0 a1 a2 a3 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_replace_no_contains` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_replace_no_contains x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_no_contains.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_no_contains
  unfold EoCases.__eo_prog_str_replace_no_contains.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_no_contains x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_replace_no_contains.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_no_contains x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dno_2dcontains_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_one_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_one_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  store_step with CtorSpec.eo_str_2elen.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v10 h_v11 dropping h_v6 h_v7 h_v8 hinv1 s1 v6 v7 v8
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 1#u32 (1) (by rfl) hinv2 h64 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v10 h_v11 h_v12 hinv2 s2 v10 v11 v12
  pat_same v4 v13 with h_v4 h_v13 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_one_pre.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v13 h_v4 hinv3 s3 v13 v4
  store_step with CtorSpec.eo_str_2ereplace.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 dropping hinv6 s6
  store_step with Store.apply_rep s7 v17 a0 _ _ hinv7 h64 h_v17 h_a0 (by ns_tac) (by ns_tac) as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 dropping h_v17 hinv7 s7 v17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 dropping hinv8 s8
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s9 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 dropping hinv9 s9
  store_step with Store.apply_rep s10 v20 a0 _ _ hinv10 h64 h_v20 h_a0 (by ns_tac) (by ns_tac) as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 dropping h_v20 hinv10 s10 v20
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 h_v21 dropping hinv11 s11
  store_step with ih.eo__24eo_5ftypeof s12 a3 _ hinv12 h64 (hG.rem hrem) h_a3 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 h_v21 h_v22 dropping hinv12 s12
  store_step with ih.eo__24eo_5fnil s13 v22 v23 _ _ hinv13 h64 (hG.rem hrem) h_v22 h_v23 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 h_v21 dropping h_v22 h_v23 hinv13 s13 v22 v23
  store_step with Store.apply_mk_rep s14 v21 v24 _ _ hinv14 h64 h_v21 h_v24 as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 h_v19 dropping h_v21 h_v24 hinv14 s14 v21 v24
  step as ⟨e_v26, he_v26⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s15 e_v26 (by rw [he_v26]; rfl) h_v19 h_a4 h_v25 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 h_v18 dropping h_v19 h_v25 he_v26 hinv15 e_v26 s15 v19 v25
  store_step with Store.apply_mk_rep s16 v18 v26 _ _ hinv16 h64 h_v18 h_v26 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 h_v16 dropping h_v18 h_v26 hinv16 s16 v18 v26
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s17 e_v28 (by rw [he_v28]; rfl) h_v16 h_a3 h_v27 hinv17 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 h_v15 dropping h_v16 h_v27 he_v28 hinv17 e_v28 s17 v16 v27
  store_step with Store.apply_mk_rep s18 v15 v28 _ _ hinv18 h64 h_v15 h_v28 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 dropping h_v15 h_v28 hinv18 s18 v15 v28
  store_step with Store.apply_mk_rep s19 v29 a1 _ _ hinv19 h64 h_v29 h_a1 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 dropping h_v29 hinv19 s19 v29
  store_step with Store.apply_mk_rep s20 v30 a2 _ _ hinv20 h64 h_v30 h_a2 as ⟨v31, s21, hinv21, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v14 dropping h_v30 hinv20 s20 v30
  store_step with Store.apply_mk_rep s21 v14 v31 _ _ hinv21 h64 h_v14 h_v31 as ⟨v32, s22, hinv22, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v14 h_v31 hinv21 s21 v14 v31
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v33, s23, hinv23, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 dropping hinv22 s22
  store_step with CtorSpec.eo_str_2ereplace.constant s23 hinv23 h64 as ⟨v34, s24, hinv24, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping hinv23 s23
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v35, s25, hinv25, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping hinv24 s24
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s25 hinv25 h64 as ⟨v36, s26, hinv26, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 h_v35 dropping hinv25 s25
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s26 hinv26 h64 as ⟨v37, s27, hinv27, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 h_v35 h_v36 dropping hinv26 s26
  store_step with Store.apply_rep s27 v37 a0 _ _ hinv27 h64 h_v37 h_a0 (by ns_tac) (by ns_tac) as ⟨v38, s28, hinv28, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 h_v35 h_v36 dropping h_v37 hinv27 s27 v37
  store_step with Store.apply_rep s28 v38 a4 _ _ hinv28 h64 h_v38 h_a4 (by ns_tac) (by ns_tac) as ⟨v39, s29, hinv29, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 h_v35 h_v36 dropping h_v38 hinv28 s28 v38
  step as ⟨e_v40, he_v40⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s29 e_v40 (by rw [he_v40]; rfl) h_v36 h_a3 h_v39 hinv29 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v40, s30, hinv30, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 h_v35 dropping h_v36 h_v39 he_v40 hinv29 e_v40 s29 v36 v39
  step as ⟨e_v41, he_v41⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s30 e_v41 (by rw [he_v41]; rfl) h_v35 h_v40 hinv30 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v41, s31, hinv31, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping h_v35 h_v40 he_v41 hinv30 e_v41 s30 v35 v40
  store_step with Store.apply_mk_rep s31 v34 v41 _ _ hinv31 h64 h_v34 h_v41 as ⟨v42, s32, hinv32, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping h_v34 h_v41 hinv31 s31 v34 v41
  store_step with Store.apply_mk_rep s32 v42 a1 _ _ hinv32 h64 h_v42 h_a1 as ⟨v43, s33, hinv33, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping h_v42 hinv32 s32 v42
  store_step with Store.apply_mk_rep s33 v43 a2 _ _ hinv33 h64 h_v43 h_a2 as ⟨v44, s34, hinv34, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping h_v43 hinv33 s33 v43
  store_step with Store.apply_mk_rep s34 v33 v44 _ _ hinv34 h64 h_v33 h_v44 as ⟨v45, s35, hinv35, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 dropping h_v33 h_v44 hinv34 s34 v33 v44
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v46, s36, hinv36, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 dropping hinv35 s35
  store_step with Store.apply_rep s36 v46 a0 _ _ hinv36 h64 h_v46 h_a0 (by ns_tac) (by ns_tac) as ⟨v47, s37, hinv37, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 dropping h_v46 hinv36 s36 v46
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s37 hinv37 h64 as ⟨v48, s38, hinv38, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 dropping hinv37 s37
  store_step with CtorSpec.eo_str_2ereplace.constant s38 hinv38 h64 as ⟨v49, s39, hinv39, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 h_v48 dropping hinv38 s38
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v50, s40, hinv40, h_v50⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 h_v48 h_v49 dropping hinv39 s39
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s40 hinv40 h64 as ⟨v51, s41, hinv41, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 h_v48 h_v49 h_v50 dropping hinv40 s40
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v52, s42, hinv42, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 h_v48 h_v49 h_v50 h_v51 dropping hinv41 s41
  store_step with Store.apply_rep s42 v52 a0 _ _ hinv42 h64 h_v52 h_a0 (by ns_tac) (by ns_tac) as ⟨v53, s43, hinv43, h_v53⟩ growing hG carrying h_a1 h_a2 h_a3 h_a4 h_v32 h_v45 h_v47 h_v48 h_v49 h_v50 h_v51 dropping h_a0 h_v52 hinv42 s42 v52
  store_step with Store.apply_rep s43 v53 a4 _ _ hinv43 h64 h_v53 h_a4 (by ns_tac) (by ns_tac) as ⟨v54, s44, hinv44, h_v54⟩ growing hG carrying h_a1 h_a2 h_a3 h_v32 h_v45 h_v47 h_v48 h_v49 h_v50 h_v51 dropping h_a4 h_v53 hinv43 s43 v53
  step as ⟨e_v55, he_v55⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s44 e_v55 (by rw [he_v55]; rfl) h_v51 h_a3 h_v54 hinv44 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s45, hinv45, h_v55⟩ growing hG carrying h_a1 h_a2 h_v32 h_v45 h_v47 h_v48 h_v49 h_v50 dropping h_a3 h_v51 h_v54 he_v55 hinv44 e_v55 s44 v51 v54
  step as ⟨e_v56, he_v56⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s45 e_v56 (by rw [he_v56]; rfl) h_v50 h_v55 hinv45 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v56, s46, hinv46, h_v56⟩ growing hG carrying h_a1 h_a2 h_v32 h_v45 h_v47 h_v48 h_v49 dropping h_v50 h_v55 he_v56 hinv45 e_v56 s45 v50 v55
  store_step with Store.apply_mk_rep s46 v49 v56 _ _ hinv46 h64 h_v49 h_v56 as ⟨v57, s47, hinv47, h_v57⟩ growing hG carrying h_a1 h_a2 h_v32 h_v45 h_v47 h_v48 dropping h_v49 h_v56 hinv46 s46 v49 v56
  store_step with Store.apply_mk_rep s47 v57 a1 _ _ hinv47 h64 h_v57 h_a1 as ⟨v58, s48, hinv48, h_v58⟩ growing hG carrying h_a2 h_v32 h_v45 h_v47 h_v48 dropping h_a1 h_v57 hinv47 s47 v57
  store_step with Store.apply_mk_rep s48 v58 a2 _ _ hinv48 h64 h_v58 h_a2 as ⟨v59, s49, hinv49, h_v59⟩ growing hG carrying h_v32 h_v45 h_v47 h_v48 dropping h_a2 h_v58 hinv48 s48 v58
  store_step with ih.eo__24eo_5ftypeof s49 v59 _ hinv49 h64 (hG.rem hrem) h_v59 as ⟨v60, s50, hinv50, h_v60⟩ growing hG carrying h_v32 h_v45 h_v47 h_v48 dropping h_v59 hinv49 s49 v59
  store_step with ih.eo__24eo_5fnil s50 v48 v60 _ _ hinv50 h64 (hG.rem hrem) h_v48 h_v60 as ⟨v61, s51, hinv51, h_v61⟩ growing hG carrying h_v32 h_v45 h_v47 dropping h_v48 h_v60 hinv50 s50 v48 v60
  store_step with Store.apply_mk_rep s51 v47 v61 _ _ hinv51 h64 h_v47 h_v61 as ⟨v62, s52, hinv52, h_v62⟩ growing hG carrying h_v32 h_v45 dropping h_v47 h_v61 hinv51 s51 v47 v61
  store_step with Store.apply_mk_rep s52 v45 v62 _ _ hinv52 h64 h_v45 h_v62 as ⟨v63, s53, hinv53, h_v63⟩ growing hG carrying h_v32 dropping h_v45 h_v62 hinv52 s52 v45 v62
  store_step with Store.apply_mk_rep s53 v32 v63 _ _ hinv53 h64 h_v32 h_v63 as ⟨v64, s54, hinv54, h_v64⟩ growing hG carrying dropping h_v32 h_v63 hinv53 s53 v32 v63
  case_done hinv54 hG with h_v64 in EoCases.__eo_prog_str_replace_one_pre.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11

/-- Case 0 of `$eo_prog_str-replace-one-pre`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_one_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_one_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s a0 a1 a2 a3 a4 a5 = case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s a0 a1 a2 a3 a4 a5 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_replace_one_pre` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_replace_one_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_one_pre.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_one_pre
  unfold EoCases.__eo_prog_str_replace_one_pre.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_one_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_replace_one_pre.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_one_pre x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_prefix.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_prefix.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 h_v7 hinv8 s8 v1 v7
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_a2 h_a3 h_v0 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v9 a3 _ _ hinv10 h64 h_v9 h_a3 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_a2 h_a3 h_v0 dropping h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v0 v10 _ _ hinv11 h64 h_v0 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_v0 h_v10 hinv11 s11 v0 v10
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a1 h_a2 h_a3 h_v11 dropping hinv12 s12
  store_step with Store.apply_rep s13 v12 a3 _ _ hinv13 h64 h_v12 h_a3 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a1 h_a2 h_v11 dropping h_a3 h_v12 hinv13 s13 v12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a1 h_a2 h_v11 h_v13 dropping hinv14 s14
  store_step with Store.apply_rep s15 v14 a1 _ _ hinv15 h64 h_v14 h_a1 (by ns_tac) (by ns_tac) as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a2 h_v11 h_v13 dropping h_a1 h_v14 hinv15 s15 v14
  store_step with Store.apply_rep s16 v15 a2 _ _ hinv16 h64 h_v15 h_a2 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_v11 h_v13 dropping h_a2 h_v15 hinv16 s16 v15
  store_step with Store.apply_rep s17 v13 v16 _ _ hinv17 h64 h_v13 h_v16 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v11 dropping h_v13 h_v16 hinv17 s17 v13 v16
  store_step with Store.apply_rep s18 v11 v17 _ _ hinv18 h64 h_v11 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying dropping h_v11 h_v17 hinv18 s18 v11 v17
  case_done hinv19 hG with h_v18 in EoCases.__eo_prog_str_replace_prefix.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_replace_prefix` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dprefix.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_replace_prefix x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_prefix.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_prefix
  unfold EoCases.__eo_prog_str_replace_prefix.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_prefix x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dprefix.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_replace_prefix.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dprefix_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dprefix.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dprefix
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_prefix x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_prefix_concat.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_prefix_concat.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping hinv1 s1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping hinv4 s4
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s5 e_v5 (by rw [he_v5]; rfl) h_v4 h_a1 h_a2 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 h_v3 dropping h_v4 he_v5 hinv5 e_v5 s5 v4
  store_step with Store.apply_mk_rep s6 v3 v5 _ _ hinv6 h64 h_v3 h_v5 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v1 dropping h_v3 h_v5 hinv6 s6 v3 v5
  store_step with Store.apply_mk_rep s7 v1 v6 _ _ hinv7 h64 h_v1 h_v6 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 dropping h_v1 h_v6 hinv7 s7 v1 v6
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v0 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v8 a0 _ _ hinv9 h64 h_v8 h_a0 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a1 h_a2 h_a3 h_v0 h_v7 dropping h_a0 h_v8 hinv9 s9 v8
  store_step with Store.apply_rep s10 v9 a1 _ _ hinv10 h64 h_v9 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a2 h_a3 h_v0 h_v7 dropping h_a1 h_v9 hinv10 s10 v9
  store_step with Store.apply_mk_rep s11 v7 v10 _ _ hinv11 h64 h_v7 h_v10 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a2 h_a3 h_v0 dropping h_v10 h_v7 hinv11 s11 v10 v7
  store_step with Store.apply_mk_rep s12 v11 a3 _ _ hinv12 h64 h_v11 h_a3 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a2 h_a3 h_v0 dropping h_v11 hinv12 s12 v11
  store_step with Store.apply_mk_rep s13 v0 v12 _ _ hinv13 h64 h_v0 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a2 h_a3 dropping h_v0 h_v12 hinv13 s13 v0 v12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s14 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a2 h_a3 h_v13 dropping hinv14 s14
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s15 hinv15 h64 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a2 h_a3 h_v13 h_v14 dropping hinv15 s15
  store_step with Store.apply_rep s16 v15 a3 _ _ hinv16 h64 h_v15 h_a3 (by ns_tac) (by ns_tac) as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a2 h_v13 h_v14 dropping h_a3 h_v15 hinv16 s16 v15
  store_step with Store.apply_rep s17 v16 a2 _ _ hinv17 h64 h_v16 h_a2 (by ns_tac) (by ns_tac) as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_v13 h_v14 dropping h_a2 h_v16 hinv17 s17 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s18 e_v18 (by rw [he_v18]; rfl) h_v14 h_v17 hinv18 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_v13 dropping h_v14 h_v17 he_v18 hinv18 e_v18 s18 v14 v17
  store_step with Store.apply_mk_rep s19 v13 v18 _ _ hinv19 h64 h_v13 h_v18 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying dropping h_v13 h_v18 hinv19 s19 v13 v18
  case_done hinv20 hG with h_v19 in EoCases.__eo_prog_str_replace_prefix_concat.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_replace_prefix_concat` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_replace_prefix_concat x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_prefix_concat.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_prefix_concat
  unfold EoCases.__eo_prog_str_replace_prefix_concat.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_prefix_concat x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_replace_prefix_concat.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_prefix_concat x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dprefix_2dconcat_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_all_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_all_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  store_step with CtorSpec.eo_str_2ereplace_5fre_5fall.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_is_str s2 e_v17 (by rw [he_v17]; rfl) h_v15 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v14 h_v16 he_v17 hinv2 e_v17 s2 v14 v16
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v17 dropping hinv3 s3
  have h_req_v47 := (show requires_2_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s4 v17 v18 v15 v12 v9 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v17 v18 with h_v17 h_v18 using hinv4 hG
    req_stuck h_v17 as hq_v17 using hinv4 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v17 h_v18 hinv4 s4 v17 v18
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 dropping hinv5 s5
    step as ⟨e_v21, he_v21⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s6 e_v21 (by rw [he_v21]; rfl) h_v20 h_v15 hinv6 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
    store_step with ih.eo__24str_5fflatten s7 v21 _ hinv7 h64 (hG.rem hrem) h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 dropping h_v21 hinv7 s7 v21
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 dropping hinv8 s8
    store_step with CtorSpec.eo_re_2einter.constant s9 hinv9 h64 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 dropping hinv9 s9
    store_step with Store.apply_rep s10 v24 v12 _ _ hinv10 h64 h_v24 h_v12 (by ns_tac) (by ns_tac) as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 dropping h_v24 hinv10 s10 v24
    store_step with CtorSpec.eo_re_2einter.constant s11 hinv11 h64 as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 dropping hinv11 s11
    store_step with CtorSpec.eo_re_2ecomp.constant s12 hinv12 h64 as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v26 dropping hinv12 s12
    store_step with CtorSpec.eo_str_2eto_5fre.constant s13 hinv13 h64 as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v26 h_v27 dropping hinv13 s13
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s14 _ _ rfl hinv14 h64 as ⟨v29, s15, hinv15, h_v29⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v26 h_v27 h_v28 dropping hinv14 s14
    store_step with Store.apply_rep s15 v28 v29 _ _ hinv15 h64 h_v28 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s16, hinv16, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v26 h_v27 dropping h_v28 h_v29 hinv15 s15 v28 v29
    store_step with Store.apply_rep s16 v27 v30 _ _ hinv16 h64 h_v27 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v26 dropping h_v27 h_v30 hinv16 s16 v27 v30
    store_step with Store.apply_rep s17 v26 v31 _ _ hinv17 h64 h_v26 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s18, hinv18, h_v32⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 dropping h_v26 h_v31 hinv17 s17 v26 v31
    store_step with CtorSpec.eo_re_2eall.constant s18 hinv18 h64 as ⟨v33, s19, hinv19, h_v33⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 h_v32 dropping hinv18 s18
    store_step with Store.apply_rep s19 v32 v33 _ _ hinv19 h64 h_v32 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s20, hinv20, h_v34⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v25 dropping h_v32 h_v33 hinv19 s19 v32 v33
    store_step with Store.apply_rep s20 v25 v34 _ _ hinv20 h64 h_v25 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s21, hinv21, h_v35⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 dropping h_v25 h_v34 hinv20 s20 v25 v34
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s21 0#u32 (0) (by rfl) hinv21 h64 as ⟨v36, s22, hinv22, h_v36⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 h_v22 h_v23 h_v35 dropping hinv21 s21
    store_step with ih.eo__24str_5feval_5freplace_5fre_5fall_5frec s22 v22 v23 v35 v9 v36 _ _ _ _ _ hinv22 h64 (hG.rem hrem) h_v22 h_v23 h_v35 h_v9 h_v36 as ⟨v37, s23, hinv23, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v19 dropping h_v22 h_v23 h_v35 h_v36 hinv22 s22 v22 v23 v35 v36
    step as ⟨e_v38, he_v38⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s23 e_v38 (by rw [he_v38]; rfl) h_v19 h_v37 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v38, s24, hinv24, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v19 h_v37 he_v38 hinv23 e_v38 s23 v19 v37
    have h_req_v46 := (show requires_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s24 v38 v2 v15 v12 v9 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s24
      req_same v38 v2 with h_v38 h_v2 using hinv24 hG
      req_stuck h_v38 as hq_v38 using hinv24 hG
      store_step with CtorSpec.eo__3d.constant s24 hinv24 h64 as ⟨v39, s25, hinv25, h_v39⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v38 hinv24 s24 v38
      store_step with CtorSpec.eo_str_2ereplace_5fre_5fall.constant s25 hinv25 h64 as ⟨v40, s26, hinv26, h_v40⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v39 dropping hinv25 s25
      store_step with Store.apply_rep s26 v40 v15 _ _ hinv26 h64 h_v40 h_v15 (by ns_tac) (by ns_tac) as ⟨v41, s27, hinv27, h_v41⟩ growing hG carrying h_v2 h_v9 h_v12 h_v39 dropping h_v15 h_v40 hinv26 s26 v15 v40
      store_step with Store.apply_rep s27 v41 v12 _ _ hinv27 h64 h_v41 h_v12 (by ns_tac) (by ns_tac) as ⟨v42, s28, hinv28, h_v42⟩ growing hG carrying h_v2 h_v9 h_v39 dropping h_v12 h_v41 hinv27 s27 v12 v41
      store_step with Store.apply_rep s28 v42 v9 _ _ hinv28 h64 h_v42 h_v9 (by ns_tac) (by ns_tac) as ⟨v43, s29, hinv29, h_v43⟩ growing hG carrying h_v2 h_v39 dropping h_v42 h_v9 hinv28 s28 v42 v9
      store_step with Store.apply_rep s29 v39 v43 _ _ hinv29 h64 h_v39 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s30, hinv30, h_v44⟩ growing hG carrying h_v2 dropping h_v39 h_v43 hinv29 s29 v39 v43
      store_step with Store.apply_rep s30 v44 v2 _ _ hinv30 h64 h_v44 h_v2 (by ns_tac) (by ns_tac) as ⟨v45, s31, hinv31, h_v45⟩ growing hG carrying dropping h_v2 h_v44 hinv30 s30 v2 v44
      req_done hinv31 hG with h_v45 using hq_v38)
    store_step with h_req_v46 as ⟨v46, s32, hinv32, h_v46⟩ growing hG carrying dropping h_req_v46 h_v12 h_v15 h_v2 h_v38 h_v9 hinv24 s24 v12 v15 v2 v38 v9
    req_done hinv32 hG with h_v46 using hq_v17)
  store_step with h_req_v47 as ⟨v47, s33, hinv33, h_v47⟩ growing hG carrying dropping h_req_v47 h_v12 h_v15 h_v17 h_v18 h_v2 h_v9 hinv4 s4 v12 v15 v17 v18 v2 v9
  case_done hinv33 hG with h_v47 in EoCases.__eo_prog_str_replace_re_all_eval.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15

/-- Case 0 of `$eo_prog_str-replace-re-all-eval`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_all_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_all_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_replace_re_all_eval.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_str_replace_re_all_eval` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_replace_re_all_eval x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_re_all_eval.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_re_all_eval
  unfold EoCases.__eo_prog_str_replace_re_all_eval.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_re_all_eval x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_replace_re_all_eval.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_re_all_eval x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_all_none.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_all_none.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2ereplace_5fre_5fall.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2enone.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 dropping h_a1 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_a0 h_v6 hinv7 s7 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_str_replace_re_all_none.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_replace_re_all_none` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_replace_re_all_none x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_re_all_none.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_re_all_none
  unfold EoCases.__eo_prog_str_replace_re_all_none.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_re_all_none x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_replace_re_all_none.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_re_all_none x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  store_step with CtorSpec.eo_str_2ereplace_5fre.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_is_str s2 e_v17 (by rw [he_v17]; rfl) h_v15 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v14 h_v16 he_v17 hinv2 e_v17 s2 v14 v16
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v17 dropping hinv3 s3
  have h_req_v34 := (show requires_1_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s4 v17 v18 v15 v12 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v17 v18 with h_v17 h_v18 using hinv4 hG
    req_stuck h_v17 as hq_v17 using hinv4 hG
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v17 h_v18 hinv4 s4 v17 v18
    step as ⟨e_v20, he_v20⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v20 (by rw [he_v20]; rfl) h_v19 h_v15 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v19 he_v20 hinv5 e_v20 s5 v19
    store_step with ih.eo__24str_5fflatten s6 v20 _ hinv6 h64 (hG.rem hrem) h_v20 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v20 hinv6 s6 v20
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s7 hinv7 h64 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 dropping hinv7 s7
    store_step with Store.apply_rep s8 v22 v12 _ _ hinv8 h64 h_v22 h_v12 (by ns_tac) (by ns_tac) as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 dropping h_v22 hinv8 s8 v22
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s9 hinv9 h64 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 dropping hinv9 s9
    store_step with CtorSpec.eo_re_2eall.constant s10 hinv10 h64 as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 h_v24 dropping hinv10 s10
    store_step with Store.apply_rep s11 v24 v25 _ _ hinv11 h64 h_v24 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 dropping h_v24 h_v25 hinv11 s11 v24 v25
    store_step with CtorSpec.eo_str_2eto_5fre.constant s12 hinv12 h64 as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 h_v26 dropping hinv12 s12
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s13 _ _ rfl hinv13 h64 as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 h_v26 h_v27 dropping hinv13 s13
    store_step with Store.apply_rep s14 v27 v28 _ _ hinv14 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s15, hinv15, h_v29⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 h_v26 dropping h_v27 h_v28 hinv14 s14 v27 v28
    store_step with Store.apply_rep s15 v26 v29 _ _ hinv15 h64 h_v26 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s16, hinv16, h_v30⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v23 dropping h_v26 h_v29 hinv15 s15 v26 v29
    store_step with Store.apply_rep s16 v23 v30 _ _ hinv16 h64 h_v23 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 dropping h_v23 h_v30 hinv16 s16 v23 v30
    try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
    store_step with Store.literal_int_u32_spec s17 0#u32 (0) (by rfl) hinv17 h64 as ⟨v32, s18, hinv18, h_v32⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v21 h_v31 dropping hinv17 s17
    store_step with ih.eo__24str_5ffirst_5fmatch_5frec s18 v21 v12 v31 v32 _ _ _ _ hinv18 h64 (hG.rem hrem) h_v21 h_v12 h_v31 h_v32 as ⟨v33, s19, hinv19, h_v33⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v21 h_v31 h_v32 hinv18 s18 v21 v31 v32
    req_done hinv19 hG with h_v33 using hq_v17)
  store_step with h_req_v34 as ⟨v34, s20, hinv20, h_v34⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_req_v34 h_v17 h_v18 hinv4 s4 v17 v18
  store_step with ih.eo__24str_5feval_5freplace_5fre s20 v15 v12 v9 v34 _ _ _ _ hinv20 h64 (hG.rem hrem) h_v15 h_v12 h_v9 h_v34 as ⟨v35, s21, hinv21, h_v35⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v34 hinv20 s20 v34
  have h_req_v43 := (show requires_2_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s21 v35 v2 v15 v12 v9 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_2_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s21
    req_same v35 v2 with h_v35 h_v2 using hinv21 hG
    req_stuck h_v35 as hq_v35 using hinv21 hG
    store_step with CtorSpec.eo__3d.constant s21 hinv21 h64 as ⟨v36, s22, hinv22, h_v36⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 dropping h_v35 hinv21 s21 v35
    store_step with CtorSpec.eo_str_2ereplace_5fre.constant s22 hinv22 h64 as ⟨v37, s23, hinv23, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v15 h_v36 dropping hinv22 s22
    store_step with Store.apply_rep s23 v37 v15 _ _ hinv23 h64 h_v37 h_v15 (by ns_tac) (by ns_tac) as ⟨v38, s24, hinv24, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v36 dropping h_v15 h_v37 hinv23 s23 v15 v37
    store_step with Store.apply_rep s24 v38 v12 _ _ hinv24 h64 h_v38 h_v12 (by ns_tac) (by ns_tac) as ⟨v39, s25, hinv25, h_v39⟩ growing hG carrying h_v2 h_v9 h_v36 dropping h_v12 h_v38 hinv24 s24 v12 v38
    store_step with Store.apply_rep s25 v39 v9 _ _ hinv25 h64 h_v39 h_v9 (by ns_tac) (by ns_tac) as ⟨v40, s26, hinv26, h_v40⟩ growing hG carrying h_v2 h_v36 dropping h_v39 h_v9 hinv25 s25 v39 v9
    store_step with Store.apply_rep s26 v36 v40 _ _ hinv26 h64 h_v36 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s27, hinv27, h_v41⟩ growing hG carrying h_v2 dropping h_v36 h_v40 hinv26 s26 v36 v40
    store_step with Store.apply_rep s27 v41 v2 _ _ hinv27 h64 h_v41 h_v2 (by ns_tac) (by ns_tac) as ⟨v42, s28, hinv28, h_v42⟩ growing hG carrying dropping h_v2 h_v41 hinv27 s27 v2 v41
    req_done hinv28 hG with h_v42 using hq_v35)
  store_step with h_req_v43 as ⟨v43, s29, hinv29, h_v43⟩ growing hG carrying dropping h_req_v43 h_v12 h_v15 h_v2 h_v35 h_v9 hinv21 s21 v12 v15 v2 v35 v9
  case_done hinv29 hG with h_v43 in EoCases.__eo_prog_str_replace_re_eval.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15

/-- Case 0 of `$eo_prog_str-replace-re-eval`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_eval.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_eval.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_replace_re_eval.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__eo_prog_str_replace_re_eval` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_prog_str_replace_re_eval x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_re_eval.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_re_eval
  unfold EoCases.__eo_prog_str_replace_re_eval.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_re_eval x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_prog_str_replace_re_eval.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s1 a0) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_re_eval x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_re_none.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_re_none.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2ereplace_5fre.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_re_2enone.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v3 hinv4 s4 v2 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v0 dropping h_a1 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v0 v5 _ _ hinv6 h64 h_v0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 dropping h_v0 h_v5 hinv6 s6 v0 v5
  store_step with Store.apply_rep s7 v6 a0 _ _ hinv7 h64 h_v6 h_a0 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_a0 h_v6 hinv7 s7 v6
  case_done hinv8 hG with h_v7 in EoCases.__eo_prog_str_replace_re_none.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_replace_re_none` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_replace_re_none x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_re_none.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_re_none
  unfold EoCases.__eo_prog_str_replace_re_none.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_re_none x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_replace_re_none.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_re_none x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_self.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_self.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2ereplace.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with Store.apply_rep s3 v2 a0 _ _ hinv3 h64 h_v2 h_a0 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a1 h_v0 dropping h_a0 h_v2 hinv3 s3 v2
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_v0 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 dropping h_v0 h_v4 hinv5 s5 v0 v4
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a1 h_v5 hinv6 s6 v5
  case_done hinv7 hG with h_v6 in EoCases.__eo_prog_str_replace_self.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_replace_self` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dself.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_replace_self x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_self.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_self
  unfold EoCases.__eo_prog_str_replace_self.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dself_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dself s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_self x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dself.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dself
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_replace_self.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dself_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dself.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dself
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dself s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_self x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dself_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_self_ctn_simp.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_self_ctn_simp.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_str_2ereplace.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a1 _ _ hinv4 h64 h_v3 h_a1 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v0 h_v2 dropping h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with CtorSpec.eo_str_2econtains.constant s9 hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v9 a0 _ _ hinv10 h64 h_v9 h_a0 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a1 h_v8 dropping h_a0 h_v9 hinv10 s10 v9
  store_step with Store.apply_rep s11 v10 a1 _ _ hinv11 h64 h_v10 h_a1 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v8 dropping h_a1 h_v10 hinv11 s11 v10
  store_step with Store.apply_rep s12 v8 v11 _ _ hinv12 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying dropping h_v11 h_v8 hinv12 s12 v11 v8
  case_done hinv13 hG with h_v12 in EoCases.__eo_prog_str_replace_self_ctn_simp.case_0 using hn_a0 hn_a1

/-- logos's `__eo_prog_str_replace_self_ctn_simp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_prog_str_replace_self_ctn_simp x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_self_ctn_simp.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_self_ctn_simp
  unfold EoCases.__eo_prog_str_replace_self_ctn_simp.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_self_ctn_simp x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_prog_str_replace_self_ctn_simp.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_self_ctn_simp x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

set_option maxHeartbeats 2370000 in
theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_substr_idx.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_substr_idx.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v6 h_v7 dropping h_a7 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v18 h_v20 h_v21 dropping h_v13 h_v14 h_v15 h_v17 hinv2 s2 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v18 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv4 s4 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v32 a1 with h_v32 h_a1 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v29 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v35 as ⟨v38, v39, x_v38, x_v39, h_v38, h_v39, hn_v38, hn_v39⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v40, s6, hinv6, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v18 h_v36 h_v38 h_v39 dropping h_v29 h_v31 h_v32 h_v33 h_v35 hinv5 s5 v29 v31 v32 v33 v35
  pat_same v38 v40 with h_v38 h_v40 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v39 a1 with h_v39 h_a1 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v36 a2 with h_v36 h_a2 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v18 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v42 as ⟨v45, v46, x_v45, x_v46, h_v45, h_v46, hn_v45, hn_v46⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__2b.constant s6 hinv6 h64 as ⟨v47, s7, hinv7, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v43 h_v45 h_v46 dropping h_v18 h_v36 h_v38 h_v39 h_v40 h_v42 hinv6 s6 v18 v36 v38 v39 v40 v42
  pat_same v45 v47 with h_v45 h_v47 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v46 a5 with h_v46 h_a5 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s7 0#u32 (0) (by rfl) hinv7 h64 as ⟨v48, s8, hinv8, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v11 h_v43 dropping h_v45 h_v46 h_v47 hinv7 s7 v45 v46 v47
  pat_same v43 v48 with h_v43 h_v48 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v11 as ⟨v50, v51, x_v50, x_v51, h_v50, h_v51, hn_v50, hn_v51⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__2b.constant s8 hinv8 h64 as ⟨v55, s9, hinv9, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v51 h_v53 h_v54 dropping h_v11 h_v43 h_v48 h_v50 hinv8 s8 v11 v43 v48 v50
  pat_same v53 v55 with h_v53 h_v55 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v54 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo_str_2elen.constant s9 hinv9 h64 as ⟨v59, s10, hinv10, h_v59⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v51 h_v57 h_v58 dropping h_v53 h_v54 h_v55 hinv9 s9 v53 v54 v55
  pat_same v57 v59 with h_v57 h_v59 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v58 a0 with h_v58 h_a0 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v51 as ⟨v61, v62, x_v61, x_v62, h_v61, h_v62, hn_v61, hn_v62⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v61 as ⟨v64, v65, x_v64, x_v65, h_v64, h_v65, hn_v64, hn_v65⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__2b.constant s10 hinv10 h64 as ⟨v66, s11, hinv11, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v62 h_v64 h_v65 dropping h_v51 h_v57 h_v58 h_v59 h_v61 hinv10 s10 v51 v57 v58 v59 v61
  pat_same v64 v66 with h_v64 h_v66 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s11 1#u32 (1) (by rfl) hinv11 h64 as ⟨v67, s12, hinv12, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v62 h_v65 dropping h_v64 h_v66 hinv11 s11 v64 v66
  pat_same v65 v67 with h_v65 h_v67 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v62 as ⟨v69, v70, x_v69, x_v70, h_v69, h_v70, hn_v69, hn_v70⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__2b.constant s12 hinv12 h64 as ⟨v74, s13, hinv13, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v70 h_v72 h_v73 dropping h_v62 h_v65 h_v67 h_v69 hinv12 s12 v62 v65 v67 v69
  pat_same v72 v74 with h_v72 h_v74 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_unapply h_v73 as ⟨v76, v77, x_v76, x_v77, h_v76, h_v77, hn_v76, hn_v77⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v78, s14, hinv14, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v70 h_v76 h_v77 dropping h_v72 h_v73 h_v74 hinv13 s13 v72 v73 v74
  pat_same v76 v78 with h_v76 h_v78 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  pat_same v77 a1 with h_v77 h_a1 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v79, s15, hinv15, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 h_v70 dropping h_v76 h_v77 h_v78 hinv14 s14 v76 v77 v78
  pat_same v70 v79 with h_v70 h_v79 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v80, s16, hinv16, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v4 dropping h_v70 h_v79 hinv15 s15 v70 v79
  pat_same v4 v80 with h_v4 h_v80 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_replace_substr_idx.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v81, s17, hinv17, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 dropping h_v4 h_v80 hinv16 s16 v4 v80
  store_step with CtorSpec.eo_str_2ereplace.constant s17 hinv17 h64 as ⟨v82, s18, hinv18, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 dropping hinv17 s17
  store_step with Store.apply_rep s18 v82 a0 _ _ hinv18 h64 h_v82 h_a0 (by ns_tac) (by ns_tac) as ⟨v83, s19, hinv19, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 dropping h_v82 hinv18 s18 v82
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s19 hinv19 h64 as ⟨v84, s20, hinv20, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 dropping hinv19 s19
  store_step with Store.apply_rep s20 v84 a1 _ _ hinv20 h64 h_v84 h_a1 (by ns_tac) (by ns_tac) as ⟨v85, s21, hinv21, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 dropping h_v84 hinv20 s20 v84
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v86, s22, hinv22, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 h_v85 dropping hinv21 s21
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v87, s23, hinv23, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 h_v85 h_v86 dropping hinv22 s22
  store_step with CtorSpec.eo_str_2esubstr.constant s23 hinv23 h64 as ⟨v88, s24, hinv24, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 h_v85 h_v86 h_v87 dropping hinv23 s23
  store_step with Store.apply_rep s24 v88 a3 _ _ hinv24 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s25, hinv25, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 h_v85 h_v86 h_v87 dropping h_v88 hinv24 s24 v88
  store_step with Store.apply_rep s25 v89 a4 _ _ hinv25 h64 h_v89 h_a4 (by ns_tac) (by ns_tac) as ⟨v90, s26, hinv26, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_v81 h_v83 h_v85 h_v86 h_v87 dropping h_v89 hinv25 s25 v89
  store_step with Store.apply_rep s26 v90 a5 _ _ hinv26 h64 h_v90 h_a5 (by ns_tac) (by ns_tac) as ⟨v91, s27, hinv27, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 h_v87 dropping h_a5 h_v90 hinv26 s26 v90
  store_step with Store.apply_rep s27 v87 v91 _ _ hinv27 h64 h_v87 h_v91 (by ns_tac) (by ns_tac) as ⟨v92, s28, hinv28, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 dropping h_v87 h_v91 hinv27 s27 v87 v91
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s28 hinv28 h64 as ⟨v93, s29, hinv29, h_v93⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 h_v92 dropping hinv28 s28
  store_step with ih.eo__24eo_5ftypeof s29 a1 _ hinv29 h64 (hG.rem hrem) h_a1 as ⟨v94, s30, hinv30, h_v94⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 h_v92 h_v93 dropping hinv29 s29
  store_step with ih.eo__24eo_5fnil s30 v93 v94 _ _ hinv30 h64 (hG.rem hrem) h_v93 h_v94 as ⟨v95, s31, hinv31, h_v95⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 h_v92 dropping h_v93 h_v94 hinv30 s30 v93 v94
  store_step with Store.apply_mk_rep s31 v92 v95 _ _ hinv31 h64 h_v92 h_v95 as ⟨v96, s32, hinv32, h_v96⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 h_v86 dropping h_v92 h_v95 hinv31 s31 v92 v95
  step as ⟨e_v97, he_v97⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s32 e_v97 (by rw [he_v97]; rfl) h_v86 h_a2 h_v96 hinv32 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v97, s33, hinv33, h_v97⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 h_v85 dropping h_v86 h_v96 he_v97 hinv32 e_v97 s32 v86 v96
  store_step with Store.apply_mk_rep s33 v85 v97 _ _ hinv33 h64 h_v85 h_v97 as ⟨v98, s34, hinv34, h_v98⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 h_v83 dropping h_v85 h_v97 hinv33 s33 v85 v97
  store_step with Store.apply_mk_rep s34 v83 v98 _ _ hinv34 h64 h_v83 h_v98 as ⟨v99, s35, hinv35, h_v99⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 dropping h_v83 h_v98 hinv34 s34 v83 v98
  store_step with Store.apply_mk_rep s35 v99 a6 _ _ hinv35 h64 h_v99 h_a6 as ⟨v100, s36, hinv36, h_v100⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v81 dropping h_v99 hinv35 s35 v99
  store_step with Store.apply_mk_rep s36 v81 v100 _ _ hinv36 h64 h_v81 h_v100 as ⟨v101, s37, hinv37, h_v101⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 dropping h_v100 h_v81 hinv36 s36 v100 v81
  store_step with CtorSpec.eo_str_2ereplace.constant s37 hinv37 h64 as ⟨v102, s38, hinv38, h_v102⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 dropping hinv37 s37
  store_step with Store.apply_rep s38 v102 a0 _ _ hinv38 h64 h_v102 h_a0 (by ns_tac) (by ns_tac) as ⟨v103, s39, hinv39, h_v103⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 dropping h_v102 hinv38 s38 v102
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s39 hinv39 h64 as ⟨v104, s40, hinv40, h_v104⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 h_v103 dropping hinv39 s39
  store_step with Store.apply_rep s40 v104 a1 _ _ hinv40 h64 h_v104 h_a1 (by ns_tac) (by ns_tac) as ⟨v105, s41, hinv41, h_v105⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 h_v103 dropping h_v104 hinv40 s40 v104
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s41 hinv41 h64 as ⟨v106, s42, hinv42, h_v106⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 h_v103 h_v105 dropping hinv41 s41
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s42 hinv42 h64 as ⟨v107, s43, hinv43, h_v107⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 h_v103 h_v105 h_v106 dropping hinv42 s42
  store_step with CtorSpec.eo_str_2esubstr.constant s43 hinv43 h64 as ⟨v108, s44, hinv44, h_v108⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 dropping hinv43 s43
  store_step with Store.apply_rep s44 v108 a3 _ _ hinv44 h64 h_v108 h_a3 (by ns_tac) (by ns_tac) as ⟨v109, s45, hinv45, h_v109⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 dropping h_a3 h_v108 hinv44 s44 v108
  store_step with Store.apply_rep s45 v109 a4 _ _ hinv45 h64 h_v109 h_a4 (by ns_tac) (by ns_tac) as ⟨v110, s46, hinv46, h_v110⟩ growing hG carrying h_a0 h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 dropping h_a4 h_v109 hinv45 s45 v109
  store_step with CtorSpec.eo__2b.constant s46 hinv46 h64 as ⟨v111, s47, hinv47, h_v111⟩ growing hG carrying h_a0 h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 dropping hinv46 s46
  store_step with CtorSpec.eo_str_2elen.constant s47 hinv47 h64 as ⟨v112, s48, hinv48, h_v112⟩ growing hG carrying h_a0 h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v111 dropping hinv47 s47
  store_step with Store.apply_rep s48 v112 a0 _ _ hinv48 h64 h_v112 h_a0 (by ns_tac) (by ns_tac) as ⟨v113, s49, hinv49, h_v113⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v111 dropping h_a0 h_v112 hinv48 s48 v112
  store_step with Store.apply_rep s49 v111 v113 _ _ hinv49 h64 h_v111 h_v113 (by ns_tac) (by ns_tac) as ⟨v114, s50, hinv50, h_v114⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 dropping h_v111 h_v113 hinv49 s49 v111 v113
  store_step with CtorSpec.eo__2b.constant s50 hinv50 h64 as ⟨v115, s51, hinv51, h_v115⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 dropping hinv50 s50
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s51 1#u32 (1) (by rfl) hinv51 h64 as ⟨v116, s52, hinv52, h_v116⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v115 dropping hinv51 s51
  store_step with Store.apply_rep s52 v115 v116 _ _ hinv52 h64 h_v115 h_v116 (by ns_tac) (by ns_tac) as ⟨v117, s53, hinv53, h_v117⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 dropping h_v115 h_v116 hinv52 s52 v115 v116
  store_step with CtorSpec.eo__2b.constant s53 hinv53 h64 as ⟨v118, s54, hinv54, h_v118⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 dropping hinv53 s53
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s54 hinv54 h64 as ⟨v119, s55, hinv55, h_v119⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 dropping hinv54 s54
  store_step with CtorSpec.eo_str_2elen.constant s55 hinv55 h64 as ⟨v120, s56, hinv56, h_v120⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 dropping hinv55 s55
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v121, s57, hinv57, h_v121⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 h_v120 dropping hinv56 s56
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v122, s58, hinv58, h_v122⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 h_v120 h_v121 dropping hinv57 s57
  store_step with Store.apply_rep s58 v122 a1 _ _ hinv58 h64 h_v122 h_a1 (by ns_tac) (by ns_tac) as ⟨v123, s59, hinv59, h_v123⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 h_v120 h_v121 dropping h_v122 hinv58 s58 v122
  store_step with Store.apply_rep s59 v123 a2 _ _ hinv59 h64 h_v123 h_a2 (by ns_tac) (by ns_tac) as ⟨v124, s60, hinv60, h_v124⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 h_v120 h_v121 dropping h_v123 hinv59 s59 v123
  step as ⟨e_v125, he_v125⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s60 e_v125 (by rw [he_v125]; rfl) h_v121 h_v124 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v125, s61, hinv61, h_v125⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 h_v120 dropping h_v121 h_v124 he_v125 hinv60 e_v125 s60 v121 v124
  store_step with Store.apply_mk_rep s61 v120 v125 _ _ hinv61 h64 h_v120 h_v125 as ⟨v126, s62, hinv62, h_v126⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 h_v119 dropping h_v120 h_v125 hinv61 s61 v120 v125
  store_step with Store.apply_mk_rep s62 v119 v126 _ _ hinv62 h64 h_v119 h_v126 as ⟨v127, s63, hinv63, h_v127⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v118 dropping h_v119 h_v126 hinv62 s62 v119 v126
  store_step with Store.apply_mk_rep s63 v118 v127 _ _ hinv63 h64 h_v118 h_v127 as ⟨v128, s64, hinv64, h_v128⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 dropping h_v118 h_v127 hinv63 s63 v118 v127
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s64 0#u32 (0) (by rfl) hinv64 h64 as ⟨v129, s65, hinv65, h_v129⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 h_v128 dropping hinv64 s64
  store_step with Store.apply_mk_rep s65 v128 v129 _ _ hinv65 h64 h_v128 h_v129 as ⟨v130, s66, hinv66, h_v130⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 h_v117 dropping h_v128 h_v129 hinv65 s65 v128 v129
  store_step with Store.apply_mk_rep s66 v117 v130 _ _ hinv66 h64 h_v117 h_v130 as ⟨v131, s67, hinv67, h_v131⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 h_v114 dropping h_v117 h_v130 hinv66 s66 v117 v130
  store_step with Store.apply_mk_rep s67 v114 v131 _ _ hinv67 h64 h_v114 h_v131 as ⟨v132, s68, hinv68, h_v132⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 h_v110 dropping h_v114 h_v131 hinv67 s67 v114 v131
  store_step with Store.apply_mk_rep s68 v110 v132 _ _ hinv68 h64 h_v110 h_v132 as ⟨v133, s69, hinv69, h_v133⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v107 dropping h_v110 h_v132 hinv68 s68 v110 v132
  store_step with Store.apply_mk_rep s69 v107 v133 _ _ hinv69 h64 h_v107 h_v133 as ⟨v134, s70, hinv70, h_v134⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 dropping h_v107 h_v133 hinv69 s69 v107 v133
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v135, s71, hinv71, h_v135⟩ growing hG carrying h_a1 h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v134 dropping hinv70 s70
  store_step with ih.eo__24eo_5ftypeof s71 a1 _ hinv71 h64 (hG.rem hrem) h_a1 as ⟨v136, s72, hinv72, h_v136⟩ growing hG carrying h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v134 h_v135 dropping h_a1 hinv71 s71
  store_step with ih.eo__24eo_5fnil s72 v135 v136 _ _ hinv72 h64 (hG.rem hrem) h_v135 h_v136 as ⟨v137, s73, hinv73, h_v137⟩ growing hG carrying h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 h_v134 dropping h_v135 h_v136 hinv72 s72 v135 v136
  store_step with Store.apply_mk_rep s73 v134 v137 _ _ hinv73 h64 h_v134 h_v137 as ⟨v138, s74, hinv74, h_v138⟩ growing hG carrying h_a2 h_a6 h_v101 h_v103 h_v105 h_v106 dropping h_v134 h_v137 hinv73 s73 v134 v137
  step as ⟨e_v139, he_v139⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s74 e_v139 (by rw [he_v139]; rfl) h_v106 h_a2 h_v138 hinv74 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v139, s75, hinv75, h_v139⟩ growing hG carrying h_a6 h_v101 h_v103 h_v105 dropping h_a2 h_v106 h_v138 he_v139 hinv74 e_v139 s74 v106 v138
  store_step with Store.apply_mk_rep s75 v105 v139 _ _ hinv75 h64 h_v105 h_v139 as ⟨v140, s76, hinv76, h_v140⟩ growing hG carrying h_a6 h_v101 h_v103 dropping h_v105 h_v139 hinv75 s75 v105 v139
  store_step with Store.apply_mk_rep s76 v103 v140 _ _ hinv76 h64 h_v103 h_v140 as ⟨v141, s77, hinv77, h_v141⟩ growing hG carrying h_a6 h_v101 dropping h_v103 h_v140 hinv76 s76 v103 v140
  store_step with Store.apply_mk_rep s77 v141 a6 _ _ hinv77 h64 h_v141 h_a6 as ⟨v142, s78, hinv78, h_v142⟩ growing hG carrying h_v101 dropping h_a6 h_v141 hinv77 s77 v141
  store_step with Store.apply_mk_rep s78 v101 v142 _ _ hinv78 h64 h_v101 h_v142 as ⟨v143, s79, hinv79, h_v143⟩ growing hG carrying dropping h_v101 h_v142 hinv78 s78 v101 v142
  case_done hinv79 hG with h_v143 in EoCases.__eo_prog_str_replace_substr_idx.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v38 hn_v39 hn_v42 hn_v43 hn_v45 hn_v46 hn_v50 hn_v51 hn_v53 hn_v54 hn_v57 hn_v58 hn_v61 hn_v62 hn_v64 hn_v65 hn_v69 hn_v70 hn_v72 hn_v73 hn_v76 hn_v77

/-- Case 0 of `$eo_prog_str-replace-substr-idx`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) (hn_a5 : x_a5 ≠ Eo.Term.Stuck) (hn_a6 : x_a6 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_substr_idx.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_substr_idx.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6

/-- logos's `__eo_prog_str_replace_substr_idx` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_replace_substr_idx x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else if x_a5 = Eo.Term.Stuck then HasStuck.stuck else if x_a6 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_substr_idx.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_substr_idx
  unfold EoCases.__eo_prog_str_replace_substr_idx.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_substr_idx x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  stuck_check h_a5 : x_a5 as hn_a5 else hinv hG
  stuck_check h_a6 : x_a6 as hn_a6 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_a5 hn_a6 hc0 in EoCases.__eo_prog_str_replace_substr_idx.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_substr_idx x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_substr_idx_single.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_substr_idx_single.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo__3e.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v17 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo__2b.constant s2 hinv2 h64 as ⟨v22, s3, hinv3, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v20 h_v21 dropping h_v11 h_v13 h_v14 h_v15 h_v17 hinv2 s2 v11 v13 v14 v15 v17
  pat_same v20 v22 with h_v20 h_v22 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v18 h_v24 h_v25 dropping h_v20 h_v21 h_v22 hinv3 s3 v20 v21 v22
  pat_same v24 v26 with h_v24 h_v26 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_same v25 a0 with h_v25 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v18 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo__2b.constant s4 hinv4 h64 as ⟨v33, s5, hinv5, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v29 h_v31 h_v32 dropping h_v18 h_v24 h_v25 h_v26 h_v28 hinv4 s4 v18 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s5 1#u32 (1) (by rfl) hinv5 h64 as ⟨v34, s6, hinv6, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v29 h_v32 dropping h_v31 h_v33 hinv5 s5 v31 v33
  pat_same v32 v34 with h_v32 h_v34 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v35, s7, hinv7, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v29 dropping h_v32 h_v34 hinv6 s6 v32 v34
  pat_same v29 v35 with h_v29 h_v35 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v36, s8, hinv8, h_v36⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v29 h_v35 hinv7 s7 v29 v35
  pat_same v4 v36 with h_v4 h_v36 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v37, s9, hinv9, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v36 h_v4 hinv8 s8 v36 v4
  store_step with CtorSpec.eo_str_2ereplace.constant s9 hinv9 h64 as ⟨v38, s10, hinv10, h_v38⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v37 dropping hinv9 s9
  store_step with Store.apply_rep s10 v38 a0 _ _ hinv10 h64 h_v38 h_a0 (by ns_tac) (by ns_tac) as ⟨v39, s11, hinv11, h_v39⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v37 dropping h_v38 hinv10 s10 v38
  store_step with CtorSpec.eo_str_2esubstr.constant s11 hinv11 h64 as ⟨v40, s12, hinv12, h_v40⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v37 h_v39 dropping hinv11 s11
  store_step with Store.apply_rep s12 v40 a1 _ _ hinv12 h64 h_v40 h_a1 (by ns_tac) (by ns_tac) as ⟨v41, s13, hinv13, h_v41⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v37 h_v39 dropping h_v40 hinv12 s12 v40
  store_step with Store.apply_rep s13 v41 a2 _ _ hinv13 h64 h_v41 h_a2 (by ns_tac) (by ns_tac) as ⟨v42, s14, hinv14, h_v42⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v37 h_v39 dropping h_v41 hinv13 s13 v41
  store_step with Store.apply_rep s14 v42 a3 _ _ hinv14 h64 h_v42 h_a3 (by ns_tac) (by ns_tac) as ⟨v43, s15, hinv15, h_v43⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 h_v39 dropping h_a3 h_v42 hinv14 s14 v42
  store_step with Store.apply_rep s15 v39 v43 _ _ hinv15 h64 h_v39 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s16, hinv16, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 dropping h_v39 h_v43 hinv15 s15 v39 v43
  store_step with Store.apply_rep s16 v44 a4 _ _ hinv16 h64 h_v44 h_a4 (by ns_tac) (by ns_tac) as ⟨v45, s17, hinv17, h_v45⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v37 dropping h_v44 hinv16 s16 v44
  store_step with Store.apply_rep s17 v37 v45 _ _ hinv17 h64 h_v37 h_v45 (by ns_tac) (by ns_tac) as ⟨v46, s18, hinv18, h_v46⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 dropping h_v37 h_v45 hinv17 s17 v37 v45
  store_step with CtorSpec.eo_str_2ereplace.constant s18 hinv18 h64 as ⟨v47, s19, hinv19, h_v47⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v46 dropping hinv18 s18
  store_step with Store.apply_rep s19 v47 a0 _ _ hinv19 h64 h_v47 h_a0 (by ns_tac) (by ns_tac) as ⟨v48, s20, hinv20, h_v48⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v46 dropping h_v47 hinv19 s19 v47
  store_step with CtorSpec.eo_str_2esubstr.constant s20 hinv20 h64 as ⟨v49, s21, hinv21, h_v49⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v46 h_v48 dropping hinv20 s20
  store_step with Store.apply_rep s21 v49 a1 _ _ hinv21 h64 h_v49 h_a1 (by ns_tac) (by ns_tac) as ⟨v50, s22, hinv22, h_v50⟩ growing hG carrying h_a0 h_a2 h_a4 h_v46 h_v48 dropping h_a1 h_v49 hinv21 s21 v49
  store_step with Store.apply_rep s22 v50 a2 _ _ hinv22 h64 h_v50 h_a2 (by ns_tac) (by ns_tac) as ⟨v51, s23, hinv23, h_v51⟩ growing hG carrying h_a0 h_a4 h_v46 h_v48 dropping h_a2 h_v50 hinv22 s22 v50
  store_step with CtorSpec.eo__2b.constant s23 hinv23 h64 as ⟨v52, s24, hinv24, h_v52⟩ growing hG carrying h_a0 h_a4 h_v46 h_v48 h_v51 dropping hinv23 s23
  store_step with CtorSpec.eo_str_2elen.constant s24 hinv24 h64 as ⟨v53, s25, hinv25, h_v53⟩ growing hG carrying h_a0 h_a4 h_v46 h_v48 h_v51 h_v52 dropping hinv24 s24
  store_step with Store.apply_rep s25 v53 a0 _ _ hinv25 h64 h_v53 h_a0 (by ns_tac) (by ns_tac) as ⟨v54, s26, hinv26, h_v54⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v52 dropping h_a0 h_v53 hinv25 s25 v53
  store_step with Store.apply_rep s26 v52 v54 _ _ hinv26 h64 h_v52 h_v54 (by ns_tac) (by ns_tac) as ⟨v55, s27, hinv27, h_v55⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 dropping h_v52 h_v54 hinv26 s26 v52 v54
  store_step with CtorSpec.eo__2b.constant s27 hinv27 h64 as ⟨v56, s28, hinv28, h_v56⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v55 dropping hinv27 s27
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s28 1#u32 (1) (by rfl) hinv28 h64 as ⟨v57, s29, hinv29, h_v57⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v55 h_v56 dropping hinv28 s28
  store_step with Store.apply_rep s29 v56 v57 _ _ hinv29 h64 h_v56 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s30, hinv30, h_v58⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v55 dropping h_v56 h_v57 hinv29 s29 v56 v57
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v59, s31, hinv31, h_v59⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v55 h_v58 dropping hinv30 s30
  store_step with Store.apply_rep s31 v58 v59 _ _ hinv31 h64 h_v58 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s32, hinv32, h_v60⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 h_v55 dropping h_v58 h_v59 hinv31 s31 v58 v59
  store_step with Store.apply_rep s32 v55 v60 _ _ hinv32 h64 h_v55 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s33, hinv33, h_v61⟩ growing hG carrying h_a4 h_v46 h_v48 h_v51 dropping h_v55 h_v60 hinv32 s32 v55 v60
  store_step with Store.apply_rep s33 v51 v61 _ _ hinv33 h64 h_v51 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s34, hinv34, h_v62⟩ growing hG carrying h_a4 h_v46 h_v48 dropping h_v51 h_v61 hinv33 s33 v51 v61
  store_step with Store.apply_rep s34 v48 v62 _ _ hinv34 h64 h_v48 h_v62 (by ns_tac) (by ns_tac) as ⟨v63, s35, hinv35, h_v63⟩ growing hG carrying h_a4 h_v46 dropping h_v48 h_v62 hinv34 s34 v48 v62
  store_step with Store.apply_rep s35 v63 a4 _ _ hinv35 h64 h_v63 h_a4 (by ns_tac) (by ns_tac) as ⟨v64, s36, hinv36, h_v64⟩ growing hG carrying h_v46 dropping h_a4 h_v63 hinv35 s35 v63
  store_step with Store.apply_rep s36 v46 v64 _ _ hinv36 h64 h_v46 h_v64 (by ns_tac) (by ns_tac) as ⟨v65, s37, hinv37, h_v65⟩ growing hG carrying dropping h_v46 h_v64 hinv36 s36 v46 v64
  case_done hinv37 hG with h_v65 in EoCases.__eo_prog_str_replace_substr_idx_single.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18 hn_v20 hn_v21 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32

/-- Case 0 of `$eo_prog_str-replace-substr-idx-single`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_replace_substr_idx_single.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_replace_substr_idx_single.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s a0 a1 a2 a3 a4 a5 = case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s a0 a1 a2 a3 a4 a5 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_replace_substr_idx_single` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_replace_substr_idx_single x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_replace_substr_idx_single.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_replace_substr_idx_single
  unfold EoCases.__eo_prog_str_replace_substr_idx_single.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_replace_substr_idx_single x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_replace_substr_idx_single.case_0

theorem eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_replace_substr_idx_single x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a3 h_v1 h_v2 dropping h_a2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a3 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v10 h_v11 dropping h_a3 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v15 h_v18 dropping h_v17 h_v19 hinv3 s3 v17 v19
  pat_same v18 v20 with h_v18 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_unapply h_v15 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo_str_2elen.constant s4 hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 h_v22 h_v23 dropping h_v15 h_v18 h_v20 hinv4 s4 v15 v18 v20
  pat_same v22 v24 with h_v22 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  pat_same v23 a0 with h_v23 h_a0 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_v2 h_v8 dropping h_v22 h_v23 h_v24 hinv5 s5 v22 v23 v24
  pat_same v8 v25 with h_v8 h_v25 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  store_step with CtorSpec.eo__3d.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_v25 h_v8 hinv6 s6 v25 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s7 hinv7 h64 as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a0 h_a1 h_v2 h_v26 dropping hinv7 s7
  store_step with Store.apply_rep s8 v27 a0 _ _ hinv8 h64 h_v27 h_a0 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a1 h_v2 h_v26 dropping h_a0 h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v28 a1 _ _ hinv9 h64 h_v28 h_a1 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_a1 h_v2 h_v26 dropping h_v28 hinv9 s9 v28
  store_step with Store.apply_rep s10 v29 a1 _ _ hinv10 h64 h_v29 h_a1 (by ns_tac) (by ns_tac) as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_v2 h_v26 dropping h_a1 h_v29 hinv10 s10 v29
  store_step with Store.apply_rep s11 v26 v30 _ _ hinv11 h64 h_v26 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_v2 dropping h_v26 h_v30 hinv11 s11 v26 v30
  store_step with CtorSpec.eo_Seq.constant s12 hinv12 h64 as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_v2 h_v31 dropping hinv12 s12
  store_step with Store.apply_rep s13 v32 v2 _ _ hinv13 h64 h_v32 h_v2 (by ns_tac) (by ns_tac) as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_v31 dropping h_v2 h_v32 hinv13 s13 v2 v32
  store_step with ih.eo__24seq_5fempty s14 v33 _ hinv14 h64 (hG.rem hrem) h_v33 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying h_v31 dropping h_v33 hinv14 s14 v33
  store_step with Store.apply_mk_rep s15 v31 v34 _ _ hinv15 h64 h_v31 h_v34 as ⟨v35, s16, hinv16, h_v35⟩ growing hG carrying dropping h_v31 h_v34 hinv15 s15 v31 v34
  case_done hinv16 hG with h_v35 in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v22 hn_v23

/-- Case 0 of `$eo_prog_str-substr-char-start-eq-len`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  step with Store.head_is_spec s a2 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a2 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_substr_char_start_eq_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_char_start_eq_len.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_char_start_eq_len
  unfold EoCases.__eo_prog_str_substr_char_start_eq_len.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_char_start_eq_len.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_char_start_eq_len x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v57 a4 with h_v57 h_a4 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v54 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 h_v63 h_v64 dropping h_v54 h_v56 h_v57 h_v58 h_v60 hinv11 s11 v54 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v64 a2 with h_v64 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  pat_same v61 a3 with h_v61 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 dropping h_v61 h_v63 h_v64 h_v65 hinv12 s12 v61 v63 v64 v65
  pat_same v47 v66 with h_v47 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v67, s14, hinv14, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v47 h_v66 hinv13 s13 v47 v66
  pat_same v40 v67 with h_v40 h_v67 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine1.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v68, s15, hinv15, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v67 hinv14 s14 v40 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s15 hinv15 h64 as ⟨v69, s16, hinv16, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v70, s17, hinv17, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping hinv16 s16
  store_step with Store.apply_rep s17 v70 a0 _ _ hinv17 h64 h_v70 h_a0 (by ns_tac) (by ns_tac) as ⟨v71, s18, hinv18, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v70 hinv17 s17 v70
  store_step with Store.apply_rep s18 v71 a1 _ _ hinv18 h64 h_v71 h_a1 (by ns_tac) (by ns_tac) as ⟨v72, s19, hinv19, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v71 hinv18 s18 v71
  store_step with Store.apply_rep s19 v72 a2 _ _ hinv19 h64 h_v72 h_a2 (by ns_tac) (by ns_tac) as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v72 hinv19 s19 v72
  store_step with Store.apply_rep s20 v69 v73 _ _ hinv20 h64 h_v69 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping h_v69 h_v73 hinv20 s20 v69 v73
  store_step with Store.apply_rep s21 v74 a3 _ _ hinv21 h64 h_v74 h_a3 (by ns_tac) (by ns_tac) as ⟨v75, s22, hinv22, h_v75⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping h_v74 hinv21 s21 v74
  store_step with Store.apply_rep s22 v75 a4 _ _ hinv22 h64 h_v75 h_a4 (by ns_tac) (by ns_tac) as ⟨v76, s23, hinv23, h_v76⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v68 dropping h_a4 h_v75 hinv22 s22 v75
  store_step with Store.apply_rep s23 v68 v76 _ _ hinv23 h64 h_v68 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s24, hinv24, h_v77⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v68 h_v76 hinv23 s23 v68 v76
  store_step with CtorSpec.eo_str_2esubstr.constant s24 hinv24 h64 as ⟨v78, s25, hinv25, h_v78⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v77 dropping hinv24 s24
  store_step with Store.apply_rep s25 v78 a0 _ _ hinv25 h64 h_v78 h_a0 (by ns_tac) (by ns_tac) as ⟨v79, s26, hinv26, h_v79⟩ growing hG carrying h_a1 h_a2 h_a3 h_v77 dropping h_a0 h_v78 hinv25 s25 v78
  store_step with CtorSpec.eo__2b.constant s26 hinv26 h64 as ⟨v80, s27, hinv27, h_v80⟩ growing hG carrying h_a1 h_a2 h_a3 h_v77 h_v79 dropping hinv26 s26
  store_step with Store.apply_rep s27 v80 a1 _ _ hinv27 h64 h_v80 h_a1 (by ns_tac) (by ns_tac) as ⟨v81, s28, hinv28, h_v81⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 dropping h_a1 h_v80 hinv27 s27 v80
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v82, s29, hinv29, h_v82⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping hinv28 s28
  store_step with Store.apply_rep s29 v82 a3 _ _ hinv29 h64 h_v82 h_a3 (by ns_tac) (by ns_tac) as ⟨v83, s30, hinv30, h_v83⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping h_v82 hinv29 s29 v82
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v84, s31, hinv31, h_v84⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 h_v83 dropping hinv30 s30
  store_step with Store.apply_rep s31 v83 v84 _ _ hinv31 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s32, hinv32, h_v85⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 h_v81 dropping h_v83 h_v84 hinv31 s31 v83 v84
  store_step with Store.apply_rep s32 v81 v85 _ _ hinv32 h64 h_v81 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s33, hinv33, h_v86⟩ growing hG carrying h_a2 h_a3 h_v77 h_v79 dropping h_v81 h_v85 hinv32 s32 v81 v85
  store_step with Store.apply_rep s33 v79 v86 _ _ hinv33 h64 h_v79 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s34, hinv34, h_v87⟩ growing hG carrying h_a2 h_a3 h_v77 dropping h_v79 h_v86 hinv33 s33 v79 v86
  store_step with CtorSpec.eo__2d.constant s34 hinv34 h64 as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_a2 h_a3 h_v77 h_v87 dropping hinv34 s34
  store_step with Store.apply_rep s35 v88 a2 _ _ hinv35 h64 h_v88 h_a2 (by ns_tac) (by ns_tac) as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying h_a3 h_v77 h_v87 dropping h_a2 h_v88 hinv35 s35 v88
  store_step with Store.apply_rep s36 v89 a3 _ _ hinv36 h64 h_v89 h_a3 (by ns_tac) (by ns_tac) as ⟨v90, s37, hinv37, h_v90⟩ growing hG carrying h_v77 h_v87 dropping h_a3 h_v89 hinv36 s36 v89
  store_step with Store.apply_rep s37 v87 v90 _ _ hinv37 h64 h_v87 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s38, hinv38, h_v91⟩ growing hG carrying h_v77 dropping h_v87 h_v90 hinv37 s37 v87 v90
  store_step with Store.apply_rep s38 v77 v91 _ _ hinv38 h64 h_v77 h_v91 (by ns_tac) (by ns_tac) as ⟨v92, s39, hinv39, h_v92⟩ growing hG carrying dropping h_v77 h_v91 hinv38 s38 v77 v91
  case_done hinv39 hG with h_v92 in EoCases.__eo_prog_str_substr_combine1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64

/-- Case 0 of `$eo_prog_str-substr-combine1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_substr_combine1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine1
  unfold EoCases.__eo_prog_str_substr_combine1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine1.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__2d.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__2d.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v61 h_v63 h_v64 dropping h_v56 h_v57 h_v58 h_v60 hinv11 s11 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v64 a2 with h_v64 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v61 a3 with h_v61 h_a3 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  pat_same v54 a4 with h_v54 h_a4 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 dropping h_v54 h_v61 h_v63 h_v64 h_v65 hinv12 s12 v54 v61 v63 v64 v65
  pat_same v47 v66 with h_v47 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with Store.literal_boolean_spec s13 true hinv13 h64 as ⟨v67, s14, hinv14, h_v67⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v47 h_v66 hinv13 s13 v47 v66
  pat_same v40 v67 with h_v40 h_v67 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine2.case_0
  store_step with CtorSpec.eo__3d.constant s14 hinv14 h64 as ⟨v68, s15, hinv15, h_v68⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v67 hinv14 s14 v40 v67
  store_step with CtorSpec.eo_str_2esubstr.constant s15 hinv15 h64 as ⟨v69, s16, hinv16, h_v69⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 dropping hinv15 s15
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v70, s17, hinv17, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping hinv16 s16
  store_step with Store.apply_rep s17 v70 a0 _ _ hinv17 h64 h_v70 h_a0 (by ns_tac) (by ns_tac) as ⟨v71, s18, hinv18, h_v71⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v70 hinv17 s17 v70
  store_step with Store.apply_rep s18 v71 a1 _ _ hinv18 h64 h_v71 h_a1 (by ns_tac) (by ns_tac) as ⟨v72, s19, hinv19, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v68 h_v69 dropping h_v71 hinv18 s18 v71
  store_step with Store.apply_rep s19 v72 a2 _ _ hinv19 h64 h_v72 h_a2 (by ns_tac) (by ns_tac) as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 h_v69 dropping h_a2 h_v72 hinv19 s19 v72
  store_step with Store.apply_rep s20 v69 v73 _ _ hinv20 h64 h_v69 h_v73 (by ns_tac) (by ns_tac) as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v69 h_v73 hinv20 s20 v69 v73
  store_step with Store.apply_rep s21 v74 a3 _ _ hinv21 h64 h_v74 h_a3 (by ns_tac) (by ns_tac) as ⟨v75, s22, hinv22, h_v75⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v74 hinv21 s21 v74
  store_step with Store.apply_rep s22 v75 a4 _ _ hinv22 h64 h_v75 h_a4 (by ns_tac) (by ns_tac) as ⟨v76, s23, hinv23, h_v76⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v68 dropping h_v75 hinv22 s22 v75
  store_step with Store.apply_rep s23 v68 v76 _ _ hinv23 h64 h_v68 h_v76 (by ns_tac) (by ns_tac) as ⟨v77, s24, hinv24, h_v77⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v68 h_v76 hinv23 s23 v68 v76
  store_step with CtorSpec.eo_str_2esubstr.constant s24 hinv24 h64 as ⟨v78, s25, hinv25, h_v78⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v77 dropping hinv24 s24
  store_step with Store.apply_rep s25 v78 a0 _ _ hinv25 h64 h_v78 h_a0 (by ns_tac) (by ns_tac) as ⟨v79, s26, hinv26, h_v79⟩ growing hG carrying h_a1 h_a3 h_a4 h_v77 dropping h_a0 h_v78 hinv25 s25 v78
  store_step with CtorSpec.eo__2b.constant s26 hinv26 h64 as ⟨v80, s27, hinv27, h_v80⟩ growing hG carrying h_a1 h_a3 h_a4 h_v77 h_v79 dropping hinv26 s26
  store_step with Store.apply_rep s27 v80 a1 _ _ hinv27 h64 h_v80 h_a1 (by ns_tac) (by ns_tac) as ⟨v81, s28, hinv28, h_v81⟩ growing hG carrying h_a3 h_a4 h_v77 h_v79 dropping h_a1 h_v80 hinv27 s27 v80
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v82, s29, hinv29, h_v82⟩ growing hG carrying h_a3 h_a4 h_v77 h_v79 h_v81 dropping hinv28 s28
  store_step with Store.apply_rep s29 v82 a3 _ _ hinv29 h64 h_v82 h_a3 (by ns_tac) (by ns_tac) as ⟨v83, s30, hinv30, h_v83⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 dropping h_a3 h_v82 hinv29 s29 v82
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s30 0#u32 (0) (by rfl) hinv30 h64 as ⟨v84, s31, hinv31, h_v84⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 h_v83 dropping hinv30 s30
  store_step with Store.apply_rep s31 v83 v84 _ _ hinv31 h64 h_v83 h_v84 (by ns_tac) (by ns_tac) as ⟨v85, s32, hinv32, h_v85⟩ growing hG carrying h_a4 h_v77 h_v79 h_v81 dropping h_v83 h_v84 hinv31 s31 v83 v84
  store_step with Store.apply_rep s32 v81 v85 _ _ hinv32 h64 h_v81 h_v85 (by ns_tac) (by ns_tac) as ⟨v86, s33, hinv33, h_v86⟩ growing hG carrying h_a4 h_v77 h_v79 dropping h_v81 h_v85 hinv32 s32 v81 v85
  store_step with Store.apply_rep s33 v79 v86 _ _ hinv33 h64 h_v79 h_v86 (by ns_tac) (by ns_tac) as ⟨v87, s34, hinv34, h_v87⟩ growing hG carrying h_a4 h_v77 dropping h_v79 h_v86 hinv33 s33 v79 v86
  store_step with Store.apply_rep s34 v87 a4 _ _ hinv34 h64 h_v87 h_a4 (by ns_tac) (by ns_tac) as ⟨v88, s35, hinv35, h_v88⟩ growing hG carrying h_v77 dropping h_a4 h_v87 hinv34 s34 v87
  store_step with Store.apply_rep s35 v77 v88 _ _ hinv35 h64 h_v77 h_v88 (by ns_tac) (by ns_tac) as ⟨v89, s36, hinv36, h_v89⟩ growing hG carrying dropping h_v77 h_v88 hinv35 s35 v77 v88
  case_done hinv36 hG with h_v89 in EoCases.__eo_prog_str_substr_combine2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64

/-- Case 0 of `$eo_prog_str-substr-combine2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_substr_combine2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine2
  unfold EoCases.__eo_prog_str_substr_combine2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine2.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo_str_2elen.constant s10 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v53 h_v54 dropping h_v49 h_v50 h_v51 hinv10 s10 v49 v50 v51
  pat_same v53 v55 with h_v53 h_v55 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v54 as ⟨v57, v58, x_v57, x_v58, h_v57, h_v58, hn_v57, hn_v58⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v57 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v58 h_v61 h_v63 h_v64 dropping h_v53 h_v54 h_v55 h_v57 h_v60 hinv11 s11 v53 v54 v55 v57 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v64 a0 with h_v64 h_a0 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v61 a1 with h_v61 h_a1 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v58 a2 with h_v58 h_a2 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v47 as ⟨v67, v68, x_v67, x_v68, h_v67, h_v68, hn_v67, hn_v68⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v67 as ⟨v70, v71, x_v70, x_v71, h_v70, h_v71, hn_v70, hn_v71⟩ using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__2b.constant s12 hinv12 h64 as ⟨v72, s13, hinv13, h_v72⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v68 h_v70 h_v71 dropping h_v47 h_v58 h_v61 h_v63 h_v64 h_v65 h_v67 hinv12 s12 v47 v58 v61 v63 v64 v65 v67
  pat_same v70 v72 with h_v70 h_v72 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v71 a3 with h_v71 h_a3 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v68 as ⟨v74, v75, x_v74, x_v75, h_v74, h_v75, hn_v74, hn_v75⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_unapply h_v74 as ⟨v77, v78, x_v77, x_v78, h_v77, h_v78, hn_v77, hn_v78⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__2b.constant s13 hinv13 h64 as ⟨v79, s14, hinv14, h_v79⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v75 h_v77 h_v78 dropping h_v68 h_v70 h_v71 h_v72 h_v74 hinv13 s13 v68 v70 v71 v72 v74
  pat_same v77 v79 with h_v77 h_v79 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  pat_same v78 a4 with h_v78 h_a4 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v80, s15, hinv15, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v75 dropping h_v77 h_v78 h_v79 hinv14 s14 v77 v78 v79
  pat_same v75 v80 with h_v75 h_v80 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v81, s16, hinv16, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v75 h_v80 hinv15 s15 v75 v80
  pat_same v40 v81 with h_v40 h_v81 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_substr_combine3.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v82, s17, hinv17, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v81 hinv16 s16 v40 v81
  store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v83, s18, hinv18, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2esubstr.constant s18 hinv18 h64 as ⟨v84, s19, hinv19, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping hinv18 s18
  store_step with Store.apply_rep s19 v84 a0 _ _ hinv19 h64 h_v84 h_a0 (by ns_tac) (by ns_tac) as ⟨v85, s20, hinv20, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v84 hinv19 s19 v84
  store_step with Store.apply_rep s20 v85 a1 _ _ hinv20 h64 h_v85 h_a1 (by ns_tac) (by ns_tac) as ⟨v86, s21, hinv21, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v85 hinv20 s20 v85
  store_step with Store.apply_rep s21 v86 a2 _ _ hinv21 h64 h_v86 h_a2 (by ns_tac) (by ns_tac) as ⟨v87, s22, hinv22, h_v87⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 h_v83 dropping h_a2 h_v86 hinv21 s21 v86
  store_step with Store.apply_rep s22 v83 v87 _ _ hinv22 h64 h_v83 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s23, hinv23, h_v88⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v83 h_v87 hinv22 s22 v83 v87
  store_step with Store.apply_rep s23 v88 a3 _ _ hinv23 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s24, hinv24, h_v89⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v88 hinv23 s23 v88
  store_step with Store.apply_rep s24 v89 a4 _ _ hinv24 h64 h_v89 h_a4 (by ns_tac) (by ns_tac) as ⟨v90, s25, hinv25, h_v90⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v82 dropping h_v89 hinv24 s24 v89
  store_step with Store.apply_rep s25 v82 v90 _ _ hinv25 h64 h_v82 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s26, hinv26, h_v91⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v82 h_v90 hinv25 s25 v82 v90
  store_step with CtorSpec.eo_str_2esubstr.constant s26 hinv26 h64 as ⟨v92, s27, hinv27, h_v92⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v91 dropping hinv26 s26
  store_step with Store.apply_rep s27 v92 a0 _ _ hinv27 h64 h_v92 h_a0 (by ns_tac) (by ns_tac) as ⟨v93, s28, hinv28, h_v93⟩ growing hG carrying h_a1 h_a3 h_a4 h_v91 dropping h_a0 h_v92 hinv27 s27 v92
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v94, s29, hinv29, h_v94⟩ growing hG carrying h_a1 h_a3 h_a4 h_v91 h_v93 dropping hinv28 s28
  store_step with Store.apply_rep s29 v94 a1 _ _ hinv29 h64 h_v94 h_a1 (by ns_tac) (by ns_tac) as ⟨v95, s30, hinv30, h_v95⟩ growing hG carrying h_a3 h_a4 h_v91 h_v93 dropping h_a1 h_v94 hinv29 s29 v94
  store_step with CtorSpec.eo__2b.constant s30 hinv30 h64 as ⟨v96, s31, hinv31, h_v96⟩ growing hG carrying h_a3 h_a4 h_v91 h_v93 h_v95 dropping hinv30 s30
  store_step with Store.apply_rep s31 v96 a3 _ _ hinv31 h64 h_v96 h_a3 (by ns_tac) (by ns_tac) as ⟨v97, s32, hinv32, h_v97⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 dropping h_a3 h_v96 hinv31 s31 v96
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by rfl) hinv32 h64 as ⟨v98, s33, hinv33, h_v98⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 h_v97 dropping hinv32 s32
  store_step with Store.apply_rep s33 v97 v98 _ _ hinv33 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s34, hinv34, h_v99⟩ growing hG carrying h_a4 h_v91 h_v93 h_v95 dropping h_v97 h_v98 hinv33 s33 v97 v98
  store_step with Store.apply_rep s34 v95 v99 _ _ hinv34 h64 h_v95 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s35, hinv35, h_v100⟩ growing hG carrying h_a4 h_v91 h_v93 dropping h_v95 h_v99 hinv34 s34 v95 v99
  store_step with Store.apply_rep s35 v93 v100 _ _ hinv35 h64 h_v93 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s36, hinv36, h_v101⟩ growing hG carrying h_a4 h_v91 dropping h_v100 h_v93 hinv35 s35 v100 v93
  store_step with Store.apply_rep s36 v101 a4 _ _ hinv36 h64 h_v101 h_a4 (by ns_tac) (by ns_tac) as ⟨v102, s37, hinv37, h_v102⟩ growing hG carrying h_v91 dropping h_a4 h_v101 hinv36 s36 v101
  store_step with Store.apply_rep s37 v91 v102 _ _ hinv37 h64 h_v91 h_v102 (by ns_tac) (by ns_tac) as ⟨v103, s38, hinv38, h_v103⟩ growing hG carrying dropping h_v102 h_v91 hinv37 s37 v102 v91
  case_done hinv38 hG with h_v103 in EoCases.__eo_prog_str_substr_combine3.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v57 hn_v58 hn_v60 hn_v61 hn_v63 hn_v64 hn_v67 hn_v68 hn_v70 hn_v71 hn_v74 hn_v75 hn_v77 hn_v78

/-- Case 0 of `$eo_prog_str-substr-combine3`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_substr_combine3` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine3.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine3
  unfold EoCases.__eo_prog_str_substr_combine3.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine3.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine3 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine3_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v14 a1 with h_v14 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a6 h_a7 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a6 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v24 h_v25 dropping h_a6 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v32 a3 with h_v32 h_a3 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 h_v29 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v29 v34 with h_v29 h_v34 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a7 h_v22 dropping h_v29 h_v34 hinv7 s7 v29 v34
  pat_same v22 v35 with h_v22 h_v35 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a7 as ⟨v37, x_v37, h_v37⟩ else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v37 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s8 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v42 h_v43 dropping h_a7 h_v22 h_v35 h_v37 h_v39 hinv8 s8 v22 v35 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v43 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3e_3d.constant s9 hinv9 h64 as ⟨v51, s10, hinv10, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v49 h_v50 dropping h_v42 h_v43 h_v44 h_v46 hinv9 s9 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v50 as ⟨v53, v54, x_v53, x_v54, h_v53, h_v54, hn_v53, hn_v54⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v53 as ⟨v56, v57, x_v56, x_v57, h_v56, h_v57, hn_v56, hn_v57⟩ using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__2b.constant s10 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v54 h_v56 h_v57 dropping h_v49 h_v50 h_v51 h_v53 hinv10 s10 v49 v50 v51 v53
  pat_same v56 v58 with h_v56 h_v58 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v57 a3 with h_v57 h_a3 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v54 as ⟨v60, v61, x_v60, x_v61, h_v60, h_v61, hn_v60, hn_v61⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v60 as ⟨v63, v64, x_v63, x_v64, h_v63, h_v64, hn_v63, hn_v64⟩ using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__2b.constant s11 hinv11 h64 as ⟨v65, s12, hinv12, h_v65⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 h_v63 h_v64 dropping h_v54 h_v56 h_v57 h_v58 h_v60 hinv11 s11 v54 v56 v57 v58 v60
  pat_same v63 v65 with h_v63 h_v65 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v64 a4 with h_v64 h_a4 using hinv12 else hinv12 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s12 0#u32 (0) (by rfl) hinv12 h64 as ⟨v66, s13, hinv13, h_v66⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v47 h_v61 dropping h_v63 h_v64 h_v65 hinv12 s12 v63 v64 v65
  pat_same v61 v66 with h_v61 h_v66 using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v47 as ⟨v68, v69, x_v68, x_v69, h_v68, h_v69, hn_v68, hn_v69⟩ using hinv13 else hinv13 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo_str_2elen.constant s13 hinv13 h64 as ⟨v70, s14, hinv14, h_v70⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v68 h_v69 dropping h_v47 h_v61 h_v66 hinv13 s13 v47 v61 v66
  pat_same v68 v70 with h_v68 h_v70 using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v69 as ⟨v72, v73, x_v72, x_v73, h_v72, h_v73, hn_v72, hn_v73⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v72 as ⟨v75, v76, x_v75, x_v76, h_v75, h_v76, hn_v75, hn_v76⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_unapply h_v75 as ⟨v78, v79, x_v78, x_v79, h_v78, h_v79, hn_v78, hn_v79⟩ using hinv14 else hinv14 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo_str_2esubstr.constant s14 hinv14 h64 as ⟨v80, s15, hinv15, h_v80⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 h_v73 h_v76 h_v78 h_v79 dropping h_v68 h_v69 h_v70 h_v72 h_v75 hinv14 s14 v68 v69 v70 v72 v75
  pat_same v78 v80 with h_v78 h_v80 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v79 a0 with h_v79 h_a0 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v76 a1 with h_v76 h_a1 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  pat_same v73 a2 with h_v73 h_a2 using hinv15 else hinv15 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with Store.literal_boolean_spec s15 true hinv15 h64 as ⟨v81, s16, hinv16, h_v81⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v40 dropping h_v73 h_v76 h_v78 h_v79 h_v80 hinv15 s15 v73 v76 v78 v79 v80
  pat_same v40 v81 with h_v40 h_v81 using hinv16 else hinv16 hG in EoCases.__eo_prog_str_substr_combine4.case_0
  store_step with CtorSpec.eo__3d.constant s16 hinv16 h64 as ⟨v82, s17, hinv17, h_v82⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v40 h_v81 hinv16 s16 v40 v81
  store_step with CtorSpec.eo_str_2esubstr.constant s17 hinv17 h64 as ⟨v83, s18, hinv18, h_v83⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2esubstr.constant s18 hinv18 h64 as ⟨v84, s19, hinv19, h_v84⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping hinv18 s18
  store_step with Store.apply_rep s19 v84 a0 _ _ hinv19 h64 h_v84 h_a0 (by ns_tac) (by ns_tac) as ⟨v85, s20, hinv20, h_v85⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v84 hinv19 s19 v84
  store_step with Store.apply_rep s20 v85 a1 _ _ hinv20 h64 h_v85 h_a1 (by ns_tac) (by ns_tac) as ⟨v86, s21, hinv21, h_v86⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v85 hinv20 s20 v85
  store_step with Store.apply_rep s21 v86 a2 _ _ hinv21 h64 h_v86 h_a2 (by ns_tac) (by ns_tac) as ⟨v87, s22, hinv22, h_v87⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 h_v83 dropping h_v86 hinv21 s21 v86
  store_step with Store.apply_rep s22 v83 v87 _ _ hinv22 h64 h_v83 h_v87 (by ns_tac) (by ns_tac) as ⟨v88, s23, hinv23, h_v88⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping h_v83 h_v87 hinv22 s22 v83 v87
  store_step with Store.apply_rep s23 v88 a3 _ _ hinv23 h64 h_v88 h_a3 (by ns_tac) (by ns_tac) as ⟨v89, s24, hinv24, h_v89⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v82 dropping h_v88 hinv23 s23 v88
  store_step with Store.apply_rep s24 v89 a4 _ _ hinv24 h64 h_v89 h_a4 (by ns_tac) (by ns_tac) as ⟨v90, s25, hinv25, h_v90⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v82 dropping h_a4 h_v89 hinv24 s24 v89
  store_step with Store.apply_rep s25 v82 v90 _ _ hinv25 h64 h_v82 h_v90 (by ns_tac) (by ns_tac) as ⟨v91, s26, hinv26, h_v91⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v82 h_v90 hinv25 s25 v82 v90
  store_step with CtorSpec.eo_str_2esubstr.constant s26 hinv26 h64 as ⟨v92, s27, hinv27, h_v92⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v91 dropping hinv26 s26
  store_step with Store.apply_rep s27 v92 a0 _ _ hinv27 h64 h_v92 h_a0 (by ns_tac) (by ns_tac) as ⟨v93, s28, hinv28, h_v93⟩ growing hG carrying h_a1 h_a2 h_a3 h_v91 dropping h_a0 h_v92 hinv27 s27 v92
  store_step with CtorSpec.eo__2b.constant s28 hinv28 h64 as ⟨v94, s29, hinv29, h_v94⟩ growing hG carrying h_a1 h_a2 h_a3 h_v91 h_v93 dropping hinv28 s28
  store_step with Store.apply_rep s29 v94 a1 _ _ hinv29 h64 h_v94 h_a1 (by ns_tac) (by ns_tac) as ⟨v95, s30, hinv30, h_v95⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 dropping h_a1 h_v94 hinv29 s29 v94
  store_step with CtorSpec.eo__2b.constant s30 hinv30 h64 as ⟨v96, s31, hinv31, h_v96⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping hinv30 s30
  store_step with Store.apply_rep s31 v96 a3 _ _ hinv31 h64 h_v96 h_a3 (by ns_tac) (by ns_tac) as ⟨v97, s32, hinv32, h_v97⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping h_v96 hinv31 s31 v96
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s32 0#u32 (0) (by rfl) hinv32 h64 as ⟨v98, s33, hinv33, h_v98⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 h_v97 dropping hinv32 s32
  store_step with Store.apply_rep s33 v97 v98 _ _ hinv33 h64 h_v97 h_v98 (by ns_tac) (by ns_tac) as ⟨v99, s34, hinv34, h_v99⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 h_v95 dropping h_v97 h_v98 hinv33 s33 v97 v98
  store_step with Store.apply_rep s34 v95 v99 _ _ hinv34 h64 h_v95 h_v99 (by ns_tac) (by ns_tac) as ⟨v100, s35, hinv35, h_v100⟩ growing hG carrying h_a2 h_a3 h_v91 h_v93 dropping h_v95 h_v99 hinv34 s34 v95 v99
  store_step with Store.apply_rep s35 v93 v100 _ _ hinv35 h64 h_v93 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s36, hinv36, h_v101⟩ growing hG carrying h_a2 h_a3 h_v91 dropping h_v100 h_v93 hinv35 s35 v100 v93
  store_step with CtorSpec.eo__2d.constant s36 hinv36 h64 as ⟨v102, s37, hinv37, h_v102⟩ growing hG carrying h_a2 h_a3 h_v91 h_v101 dropping hinv36 s36
  store_step with Store.apply_rep s37 v102 a2 _ _ hinv37 h64 h_v102 h_a2 (by ns_tac) (by ns_tac) as ⟨v103, s38, hinv38, h_v103⟩ growing hG carrying h_a3 h_v91 h_v101 dropping h_a2 h_v102 hinv37 s37 v102
  store_step with Store.apply_rep s38 v103 a3 _ _ hinv38 h64 h_v103 h_a3 (by ns_tac) (by ns_tac) as ⟨v104, s39, hinv39, h_v104⟩ growing hG carrying h_v91 h_v101 dropping h_a3 h_v103 hinv38 s38 v103
  store_step with Store.apply_rep s39 v101 v104 _ _ hinv39 h64 h_v101 h_v104 (by ns_tac) (by ns_tac) as ⟨v105, s40, hinv40, h_v105⟩ growing hG carrying h_v91 dropping h_v101 h_v104 hinv39 s39 v101 v104
  store_step with Store.apply_rep s40 v91 v105 _ _ hinv40 h64 h_v91 h_v105 (by ns_tac) (by ns_tac) as ⟨v106, s41, hinv41, h_v106⟩ growing hG carrying dropping h_v105 h_v91 hinv40 s40 v105 v91
  case_done hinv41 hG with h_v106 in EoCases.__eo_prog_str_substr_combine4.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50 hn_v53 hn_v54 hn_v56 hn_v57 hn_v60 hn_v61 hn_v63 hn_v64 hn_v68 hn_v69 hn_v72 hn_v73 hn_v75 hn_v76 hn_v78 hn_v79

/-- Case 0 of `$eo_prog_str-substr-combine4`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_substr_combine4` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) (hw_a6 : Valid.valid x_a6) (hw_a7 : Valid.valid x_a7) :
    __eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_combine4.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_combine4
  unfold EoCases.__eo_prog_str_substr_combine4.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 a6 a7 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (x_a6 : _) (x_a7 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (h_a6 : Represents.rep s a6 x_a6) (h_a7 : Represents.rep s a7 x_a7) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s a0 a1 a2 a3 a4 a5 a6 a7 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5) (by valid_tac hinv h_a6) (by valid_tac hinv h_a7)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec n ih s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_combine4.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4 s1 a0 a1 a2 a3 a4 a5 a6 a7) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_combine4 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dcombine4_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 a6 a7 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 x_a6 x_a7 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn) (by congr_one h_a6 hn) (by congr_one h_a7 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v14 a2 with h_v14 h_a2 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 h_v11 dropping h_v13 h_v14 h_v15 hinv2 s2 v13 v14 v15
  pat_same v11 v16 with h_v11 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a5 h_v4 dropping h_v11 h_v16 hinv3 s3 v11 v16
  pat_same v4 v17 with h_v4 h_v17 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v19, x_v19, h_v19⟩ else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v19 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v21 as ⟨v24, v25, x_v24, x_v25, h_v24, h_v25, hn_v24, hn_v25⟩ using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v26, s5, hinv5, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v24 h_v25 dropping h_a5 h_v17 h_v19 h_v21 h_v4 hinv4 s4 v17 v19 v21 v4
  pat_same v24 v26 with h_v24 h_v26 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v25 as ⟨v28, v29, x_v28, x_v29, h_v28, h_v29, hn_v28, hn_v29⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v28 as ⟨v31, v32, x_v31, x_v32, h_v31, h_v32, hn_v31, hn_v32⟩ using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3e_3d.constant s5 hinv5 h64 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v29 h_v31 h_v32 dropping h_v24 h_v25 h_v26 h_v28 hinv5 s5 v24 v25 v26 v28
  pat_same v31 v33 with h_v31 h_v33 using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v32 as ⟨v35, v36, x_v35, x_v36, h_v35, h_v36, hn_v35, hn_v36⟩ using hinv6 else hinv6 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo_str_2elen.constant s6 hinv6 h64 as ⟨v37, s7, hinv7, h_v37⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v29 h_v35 h_v36 dropping h_v31 h_v32 h_v33 hinv6 s6 v31 v32 v33
  pat_same v35 v37 with h_v35 h_v37 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v36 a0 with h_v36 h_a0 using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v29 as ⟨v39, v40, x_v39, x_v40, h_v39, h_v40, hn_v39, hn_v40⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v39 as ⟨v42, v43, x_v42, x_v43, h_v42, h_v43, hn_v42, hn_v43⟩ using hinv7 else hinv7 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__2b.constant s7 hinv7 h64 as ⟨v44, s8, hinv8, h_v44⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v40 h_v42 h_v43 dropping h_v29 h_v35 h_v36 h_v37 h_v39 hinv7 s7 v29 v35 v36 v37 v39
  pat_same v42 v44 with h_v42 h_v44 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v43 a2 with h_v43 h_a2 using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v40 as ⟨v46, v47, x_v46, x_v47, h_v46, h_v47, hn_v46, hn_v47⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_unapply h_v46 as ⟨v49, v50, x_v49, x_v50, h_v49, h_v50, hn_v49, hn_v50⟩ using hinv8 else hinv8 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__2b.constant s8 hinv8 h64 as ⟨v51, s9, hinv9, h_v51⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v47 h_v49 h_v50 dropping h_v40 h_v42 h_v43 h_v44 h_v46 hinv8 s8 v40 v42 v43 v44 v46
  pat_same v49 v51 with h_v49 h_v51 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  pat_same v50 a3 with h_v50 h_a3 using hinv9 else hinv9 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by rfl) hinv9 h64 as ⟨v52, s10, hinv10, h_v52⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 h_v47 dropping h_v49 h_v50 h_v51 hinv9 s9 v49 v50 v51
  pat_same v47 v52 with h_v47 h_v52 using hinv10 else hinv10 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with Store.literal_boolean_spec s10 true hinv10 h64 as ⟨v53, s11, hinv11, h_v53⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v22 dropping h_v47 h_v52 hinv10 s10 v47 v52
  pat_same v22 v53 with h_v22 h_v53 using hinv11 else hinv11 hG in EoCases.__eo_prog_str_substr_concat1.case_0
  store_step with CtorSpec.eo__3d.constant s11 hinv11 h64 as ⟨v54, s12, hinv12, h_v54⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v22 h_v53 hinv11 s11 v22 v53
  store_step with CtorSpec.eo_str_2esubstr.constant s12 hinv12 h64 as ⟨v55, s13, hinv13, h_v55⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v56, s14, hinv14, h_v56⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 h_v55 dropping hinv13 s13
  store_step with Store.apply_rep s14 v56 a0 _ _ hinv14 h64 h_v56 h_a0 (by ns_tac) (by ns_tac) as ⟨v57, s15, hinv15, h_v57⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v54 h_v55 dropping h_v56 hinv14 s14 v56
  store_step with Store.apply_rep s15 v57 a1 _ _ hinv15 h64 h_v57 h_a1 (by ns_tac) (by ns_tac) as ⟨v58, s16, hinv16, h_v58⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 h_v55 dropping h_a1 h_v57 hinv15 s15 v57
  store_step with Store.apply_rep s16 v55 v58 _ _ hinv16 h64 h_v55 h_v58 (by ns_tac) (by ns_tac) as ⟨v59, s17, hinv17, h_v59⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v55 h_v58 hinv16 s16 v55 v58
  store_step with Store.apply_rep s17 v59 a2 _ _ hinv17 h64 h_v59 h_a2 (by ns_tac) (by ns_tac) as ⟨v60, s18, hinv18, h_v60⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v59 hinv17 s17 v59
  store_step with Store.apply_rep s18 v60 a3 _ _ hinv18 h64 h_v60 h_a3 (by ns_tac) (by ns_tac) as ⟨v61, s19, hinv19, h_v61⟩ growing hG carrying h_a0 h_a2 h_a3 h_v54 dropping h_v60 hinv18 s18 v60
  store_step with Store.apply_rep s19 v54 v61 _ _ hinv19 h64 h_v54 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s20, hinv20, h_v62⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_v54 h_v61 hinv19 s19 v54 v61
  store_step with CtorSpec.eo_str_2esubstr.constant s20 hinv20 h64 as ⟨v63, s21, hinv21, h_v63⟩ growing hG carrying h_a0 h_a2 h_a3 h_v62 dropping hinv20 s20
  store_step with Store.apply_rep s21 v63 a0 _ _ hinv21 h64 h_v63 h_a0 (by ns_tac) (by ns_tac) as ⟨v64, s22, hinv22, h_v64⟩ growing hG carrying h_a2 h_a3 h_v62 dropping h_a0 h_v63 hinv21 s21 v63
  store_step with Store.apply_rep s22 v64 a2 _ _ hinv22 h64 h_v64 h_a2 (by ns_tac) (by ns_tac) as ⟨v65, s23, hinv23, h_v65⟩ growing hG carrying h_a3 h_v62 dropping h_a2 h_v64 hinv22 s22 v64
  store_step with Store.apply_rep s23 v65 a3 _ _ hinv23 h64 h_v65 h_a3 (by ns_tac) (by ns_tac) as ⟨v66, s24, hinv24, h_v66⟩ growing hG carrying h_v62 dropping h_a3 h_v65 hinv23 s23 v65
  store_step with Store.apply_rep s24 v62 v66 _ _ hinv24 h64 h_v62 h_v66 (by ns_tac) (by ns_tac) as ⟨v67, s25, hinv25, h_v67⟩ growing hG carrying dropping h_v62 h_v66 hinv24 s24 v62 v66
  case_done hinv25 hG with h_v67 in EoCases.__eo_prog_str_substr_concat1.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v21 hn_v22 hn_v24 hn_v25 hn_v28 hn_v29 hn_v31 hn_v32 hn_v35 hn_v36 hn_v39 hn_v40 hn_v42 hn_v43 hn_v46 hn_v47 hn_v49 hn_v50

/-- Case 0 of `$eo_prog_str-substr-concat1`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_substr_concat1` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_concat1.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_concat1
  unfold EoCases.__eo_prog_str_substr_concat1.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_concat1.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_concat1 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat1_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a5 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v6 h_v7 dropping h_a5 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3e_3d.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_same v14 a3 with h_v14 h_a3 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_unapply h_v11 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo_str_2elen.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 h_v17 h_v18 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  pat_same v18 a0 with h_v18 h_a0 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v4 dropping h_v17 h_v18 h_v19 hinv3 s3 v17 v18 v19
  pat_same v4 v20 with h_v4 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_concat2.case_0
  store_step with CtorSpec.eo__3d.constant s4 hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v20 h_v4 hinv4 s4 v20 v4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping hinv5 s5
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping h_v23 hinv7 s7 v23
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping hinv8 s8
  store_step with Store.apply_rep s9 v25 a1 _ _ hinv9 h64 h_v25 h_a1 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v26 a2 _ _ hinv10 h64 h_v26 h_a2 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 h_v24 dropping h_v26 hinv10 s10 v26
  store_step with Store.apply_rep s11 v24 v27 _ _ hinv11 h64 h_v24 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 h_v22 dropping h_v24 h_v27 hinv11 s11 v24 v27
  store_step with Store.apply_rep s12 v22 v28 _ _ hinv12 h64 h_v22 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v22 h_v28 hinv12 s12 v22 v28
  store_step with Store.apply_rep s13 v29 a3 _ _ hinv13 h64 h_v29 h_a3 (by ns_tac) (by ns_tac) as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v29 hinv13 s13 v29
  store_step with Store.apply_rep s14 v30 a4 _ _ hinv14 h64 h_v30 h_a4 (by ns_tac) (by ns_tac) as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v21 dropping h_v30 hinv14 s14 v30
  store_step with Store.apply_rep s15 v21 v31 _ _ hinv15 h64 h_v21 h_v31 (by ns_tac) (by ns_tac) as ⟨v32, s16, hinv16, h_v32⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping h_v21 h_v31 hinv15 s15 v21 v31
  store_step with CtorSpec.eo_str_2esubstr.constant s16 hinv16 h64 as ⟨v33, s17, hinv17, h_v33⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 dropping hinv16 s16
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s17 hinv17 h64 as ⟨v34, s18, hinv18, h_v34⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 dropping hinv17 s17
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s18 hinv18 h64 as ⟨v35, s19, hinv19, h_v35⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping hinv18 s18
  store_step with Store.apply_rep s19 v35 a1 _ _ hinv19 h64 h_v35 h_a1 (by ns_tac) (by ns_tac) as ⟨v36, s20, hinv20, h_v36⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v32 h_v33 h_v34 dropping h_a1 h_v35 hinv19 s19 v35
  store_step with Store.apply_rep s20 v36 a2 _ _ hinv20 h64 h_v36 h_a2 (by ns_tac) (by ns_tac) as ⟨v37, s21, hinv21, h_v37⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v33 h_v34 dropping h_a2 h_v36 hinv20 s20 v36
  step as ⟨e_v38, he_v38⟩
  store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s21 e_v38 (by rw [he_v38]; rfl) h_v34 h_v37 hinv21 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v38, s22, hinv22, h_v38⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v33 dropping h_v34 h_v37 he_v38 hinv21 e_v38 s21 v34 v37
  store_step with Store.apply_mk_rep s22 v33 v38 _ _ hinv22 h64 h_v33 h_v38 as ⟨v39, s23, hinv23, h_v39⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 dropping h_v33 h_v38 hinv22 s22 v33 v38
  store_step with CtorSpec.eo__2d.constant s23 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_a0 h_a3 h_a4 h_v32 h_v39 dropping hinv23 s23
  store_step with Store.apply_rep s24 v40 a3 _ _ hinv24 h64 h_v40 h_a3 (by ns_tac) (by ns_tac) as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_a0 h_a4 h_v32 h_v39 dropping h_a3 h_v40 hinv24 s24 v40
  store_step with CtorSpec.eo_str_2elen.constant s25 hinv25 h64 as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_a0 h_a4 h_v32 h_v39 h_v41 dropping hinv25 s25
  store_step with Store.apply_rep s26 v42 a0 _ _ hinv26 h64 h_v42 h_a0 (by ns_tac) (by ns_tac) as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_a4 h_v32 h_v39 h_v41 dropping h_a0 h_v42 hinv26 s26 v42
  store_step with Store.apply_rep s27 v41 v43 _ _ hinv27 h64 h_v41 h_v43 (by ns_tac) (by ns_tac) as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_a4 h_v32 h_v39 dropping h_v41 h_v43 hinv27 s27 v41 v43
  store_step with Store.apply_mk_rep s28 v39 v44 _ _ hinv28 h64 h_v39 h_v44 as ⟨v45, s29, hinv29, h_v45⟩ growing hG carrying h_a4 h_v32 dropping h_v39 h_v44 hinv28 s28 v39 v44
  store_step with Store.apply_mk_rep s29 v45 a4 _ _ hinv29 h64 h_v45 h_a4 as ⟨v46, s30, hinv30, h_v46⟩ growing hG carrying h_v32 dropping h_a4 h_v45 hinv29 s29 v45
  store_step with Store.apply_mk_rep s30 v32 v46 _ _ hinv30 h64 h_v32 h_v46 as ⟨v47, s31, hinv31, h_v47⟩ growing hG carrying dropping h_v32 h_v46 hinv30 s30 v32 v46
  case_done hinv31 hG with h_v47 in EoCases.__eo_prog_str_substr_concat2.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_str-substr-concat2`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__eo_prog_str_substr_concat2` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hw_a5 : Valid.valid x_a5) :
    __eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_concat2.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_concat2
  unfold EoCases.__eo_prog_str_substr_concat2.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 a5 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (x_a5 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (h_a5 : Represents.rep s a5 x_a5) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s a0 a1 a2 a3 a4 a5 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4) (by valid_tac hinv h_a5)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec n ih s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 in EoCases.__eo_prog_str_substr_concat2.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2.Spec n := by
  intro s a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 h_a5
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2 s1 a0 a1 a2 a3 a4 a5) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_concat2 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dconcat2_spec m (ih m hm) s1 a0 a1 a2 a3 a4 a5 x_a0 x_a1 x_a2 x_a3 x_a4 x_a5 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn) (by congr_one h_a5 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping hinv1 s1
  store_step with Store.apply_rep s2 v1 a0 _ _ hinv2 h64 h_v1 h_a0 (by ns_tac) (by ns_tac) as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping h_v1 hinv2 s2 v1
  store_step with CtorSpec.eo_str_2esubstr.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v2 dropping hinv3 s3
  store_step with Store.apply_rep s4 v3 a0 _ _ hinv4 h64 h_v3 h_a0 (by ns_tac) (by ns_tac) as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a1 h_a2 h_v0 h_v2 dropping h_a0 h_v3 hinv4 s4 v3
  store_step with Store.apply_rep s5 v4 a1 _ _ hinv5 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a2 h_v0 h_v2 dropping h_a1 h_v4 hinv5 s5 v4
  store_step with Store.apply_rep s6 v5 a2 _ _ hinv6 h64 h_v5 h_a2 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v0 h_v2 dropping h_a2 h_v5 hinv6 s6 v5
  store_step with Store.apply_rep s7 v2 v6 _ _ hinv7 h64 h_v2 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v0 dropping h_v2 h_v6 hinv7 s7 v2 v6
  store_step with Store.apply_rep s8 v0 v7 _ _ hinv8 h64 h_v0 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v0 h_v7 hinv8 s8 v0 v7
  store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv10 s10 v8 v9
  case_done hinv11 hG with h_v10 in EoCases.__eo_prog_str_substr_ctn.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_prog_str_substr_ctn` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_prog_str_substr_ctn x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_ctn.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_ctn
  unfold EoCases.__eo_prog_str_substr_ctn.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_ctn x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dctn.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_prog_str_substr_ctn.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dctn.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dctn
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_ctn x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v1 as ⟨v3, v4, x_v3, x_v4, h_v3, h_v4, hn_v3, hn_v4⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v3 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v6 h_v7 dropping h_a4 h_v1 h_v3 v1 v3
  pat_same v6 v8 with h_v6 h_v8 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_unapply h_v10 as ⟨v13, v14, x_v13, x_v14, h_v13, h_v14, hn_v13, hn_v14⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo_str_2econtains.constant s1 hinv1 h64 as ⟨v15, s2, hinv2, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 h_v11 h_v13 h_v14 dropping h_v10 h_v6 h_v7 h_v8 hinv1 s1 v10 v6 v7 v8
  pat_same v13 v15 with h_v13 h_v15 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_same v14 a0 with h_v14 h_a0 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  pat_same v11 a1 with h_v11 h_a1 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v16, s3, hinv3, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v4 dropping h_v11 h_v13 h_v14 h_v15 hinv2 s2 v11 v13 v14 v15
  pat_same v4 v16 with h_v4 h_v16 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_ctn_contra.case_0
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v17, s4, hinv4, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping h_v16 h_v4 hinv3 s3 v16 v4
  store_step with CtorSpec.eo_str_2econtains.constant s4 hinv4 h64 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2esubstr.constant s5 hinv5 h64 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_v17 h_v18 dropping hinv5 s5
  store_step with Store.apply_rep s6 v19 a0 _ _ hinv6 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_a1 h_a2 h_a3 h_v17 h_v18 dropping h_a0 h_v19 hinv6 s6 v19
  store_step with Store.apply_rep s7 v20 a2 _ _ hinv7 h64 h_v20 h_a2 (by ns_tac) (by ns_tac) as ⟨v21, s8, hinv8, h_v21⟩ growing hG carrying h_a1 h_a3 h_v17 h_v18 dropping h_a2 h_v20 hinv7 s7 v20
  store_step with Store.apply_rep s8 v21 a3 _ _ hinv8 h64 h_v21 h_a3 (by ns_tac) (by ns_tac) as ⟨v22, s9, hinv9, h_v22⟩ growing hG carrying h_a1 h_v17 h_v18 dropping h_a3 h_v21 hinv8 s8 v21
  store_step with Store.apply_rep s9 v18 v22 _ _ hinv9 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_a1 h_v17 dropping h_v18 h_v22 hinv9 s9 v18 v22
  store_step with Store.apply_rep s10 v23 a1 _ _ hinv10 h64 h_v23 h_a1 (by ns_tac) (by ns_tac) as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v17 dropping h_a1 h_v23 hinv10 s10 v23
  store_step with Store.apply_rep s11 v17 v24 _ _ hinv11 h64 h_v17 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying dropping h_v17 h_v24 hinv11 s11 v17 v24
  store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v26, s13, hinv13, h_v26⟩ growing hG carrying h_v25 dropping hinv12 s12
  store_step with Store.apply_rep s13 v25 v26 _ _ hinv13 h64 h_v25 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s14, hinv14, h_v27⟩ growing hG carrying dropping h_v25 h_v26 hinv13 s13 v25 v26
  case_done hinv14 hG with h_v27 in EoCases.__eo_prog_str_substr_ctn_contra.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v3 hn_v4 hn_v6 hn_v7 hn_v10 hn_v11 hn_v13 hn_v14

/-- Case 0 of `$eo_prog_str-substr-ctn-contra`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 = case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 from by
    unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_substr_ctn_contra` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_ctn_contra.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_ctn_contra
  unfold EoCases.__eo_prog_str_substr_ctn_contra.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_ctn_contra.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_ctn_contra x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v10 h_v11 dropping h_a4 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v18 dropping h_v17 h_v19 hinv3 s3 v17 v19
  pat_same v18 v20 with h_v18 h_v20 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  pat_same v15 a2 with h_v15 h_a2 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 dropping h_v15 h_v18 h_v20 hinv4 s4 v15 v18 v20
  pat_same v8 v21 with h_v8 h_v21 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v21 h_v8 hinv5 s5 v21 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v22 dropping hinv6 s6
  store_step with Store.apply_rep s7 v23 a0 _ _ hinv7 h64 h_v23 h_a0 (by ns_tac) (by ns_tac) as ⟨v24, s8, hinv8, h_v24⟩ growing hG carrying h_a1 h_a2 h_v2 h_v22 dropping h_a0 h_v23 hinv7 s7 v23
  store_step with Store.apply_rep s8 v24 a1 _ _ hinv8 h64 h_v24 h_a1 (by ns_tac) (by ns_tac) as ⟨v25, s9, hinv9, h_v25⟩ growing hG carrying h_a2 h_v2 h_v22 dropping h_a1 h_v24 hinv8 s8 v24
  store_step with Store.apply_rep s9 v25 a2 _ _ hinv9 h64 h_v25 h_a2 (by ns_tac) (by ns_tac) as ⟨v26, s10, hinv10, h_v26⟩ growing hG carrying h_v2 h_v22 dropping h_a2 h_v25 hinv9 s9 v25
  store_step with Store.apply_rep s10 v22 v26 _ _ hinv10 h64 h_v22 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s11, hinv11, h_v27⟩ growing hG carrying h_v2 dropping h_v22 h_v26 hinv10 s10 v22 v26
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v28, s12, hinv12, h_v28⟩ growing hG carrying h_v2 h_v27 dropping hinv11 s11
  store_step with Store.apply_rep s12 v28 v2 _ _ hinv12 h64 h_v28 h_v2 (by ns_tac) (by ns_tac) as ⟨v29, s13, hinv13, h_v29⟩ growing hG carrying h_v27 dropping h_v2 h_v28 hinv12 s12 v2 v28
  store_step with ih.eo__24seq_5fempty s13 v29 _ hinv13 h64 (hG.rem hrem) h_v29 as ⟨v30, s14, hinv14, h_v30⟩ growing hG carrying h_v27 dropping h_v29 hinv13 s13 v29
  store_step with Store.apply_mk_rep s14 v27 v30 _ _ hinv14 h64 h_v27 h_v30 as ⟨v31, s15, hinv15, h_v31⟩ growing hG carrying dropping h_v27 h_v30 hinv14 s14 v27 v30
  case_done hinv15 hG with h_v31 in EoCases.__eo_prog_str_substr_empty_range.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18

/-- Case 0 of `$eo_prog_str-substr-empty-range`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_empty_range.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_substr_empty_range` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_range.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_range
  unfold EoCases.__eo_prog_str_substr_empty_range.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_empty_range.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_range x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  have hG := Store.Grows.refl s
  pat_unapply h_a3 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a4 h_v1 h_v2 dropping h_a3
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_destruct CtorSpec.eo__24eo_5fpf.destruct h_a4 as ⟨v5, x_v5, h_v5⟩ else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv1 else hinv1 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3d.constant s1 hinv1 h64 as ⟨v12, s2, hinv2, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v10 h_v11 dropping h_a4 h_v1 h_v3 h_v5 h_v7 hinv1 s1 v1 v3 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v14 as ⟨v17, v18, x_v17, x_v18, h_v17, h_v18, hn_v17, hn_v18⟩ using hinv2 else hinv2 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3e_3d.constant s2 hinv2 h64 as ⟨v19, s3, hinv3, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v15 h_v17 h_v18 dropping h_v10 h_v11 h_v12 h_v14 hinv2 s2 v10 v11 v12 v14
  pat_same v17 v19 with h_v17 h_v19 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_same v18 a1 with h_v18 h_a1 using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_unapply h_v15 as ⟨v21, v22, x_v21, x_v22, h_v21, h_v22, hn_v21, hn_v22⟩ using hinv3 else hinv3 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo_str_2elen.constant s3 hinv3 h64 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 h_v21 h_v22 dropping h_v15 h_v17 h_v18 h_v19 hinv3 s3 v15 v17 v18 v19
  pat_same v21 v23 with h_v21 h_v23 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  pat_same v22 a0 with h_v22 h_a0 using hinv4 else hinv4 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v24, s5, hinv5, h_v24⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v8 dropping h_v21 h_v22 h_v23 hinv4 s4 v21 v22 v23
  pat_same v8 v24 with h_v8 h_v24 using hinv5 else hinv5 hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  store_step with CtorSpec.eo__3d.constant s5 hinv5 h64 as ⟨v25, s6, hinv6, h_v25⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 dropping h_v24 h_v8 hinv5 s5 v24 v8
  store_step with CtorSpec.eo_str_2esubstr.constant s6 hinv6 h64 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying h_a0 h_a1 h_a2 h_v2 h_v25 dropping hinv6 s6
  store_step with Store.apply_rep s7 v26 a0 _ _ hinv7 h64 h_v26 h_a0 (by ns_tac) (by ns_tac) as ⟨v27, s8, hinv8, h_v27⟩ growing hG carrying h_a1 h_a2 h_v2 h_v25 dropping h_a0 h_v26 hinv7 s7 v26
  store_step with Store.apply_rep s8 v27 a1 _ _ hinv8 h64 h_v27 h_a1 (by ns_tac) (by ns_tac) as ⟨v28, s9, hinv9, h_v28⟩ growing hG carrying h_a2 h_v2 h_v25 dropping h_a1 h_v27 hinv8 s8 v27
  store_step with Store.apply_rep s9 v28 a2 _ _ hinv9 h64 h_v28 h_a2 (by ns_tac) (by ns_tac) as ⟨v29, s10, hinv10, h_v29⟩ growing hG carrying h_v2 h_v25 dropping h_a2 h_v28 hinv9 s9 v28
  store_step with Store.apply_rep s10 v25 v29 _ _ hinv10 h64 h_v25 h_v29 (by ns_tac) (by ns_tac) as ⟨v30, s11, hinv11, h_v30⟩ growing hG carrying h_v2 dropping h_v25 h_v29 hinv10 s10 v25 v29
  store_step with CtorSpec.eo_Seq.constant s11 hinv11 h64 as ⟨v31, s12, hinv12, h_v31⟩ growing hG carrying h_v2 h_v30 dropping hinv11 s11
  store_step with Store.apply_rep s12 v31 v2 _ _ hinv12 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s13, hinv13, h_v32⟩ growing hG carrying h_v30 dropping h_v2 h_v31 hinv12 s12 v2 v31
  store_step with ih.eo__24seq_5fempty s13 v32 _ hinv13 h64 (hG.rem hrem) h_v32 as ⟨v33, s14, hinv14, h_v33⟩ growing hG carrying h_v30 dropping h_v32 hinv13 s13 v32
  store_step with Store.apply_mk_rep s14 v30 v33 _ _ hinv14 h64 h_v30 h_v33 as ⟨v34, s15, hinv15, h_v34⟩ growing hG carrying dropping h_v30 h_v33 hinv14 s14 v30 v33
  case_done hinv15 hG with h_v34 in EoCases.__eo_prog_str_substr_empty_start.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_v1 hn_v2 hn_v7 hn_v8 hn_v10 hn_v11 hn_v14 hn_v15 hn_v17 hn_v18 hn_v21 hn_v22

/-- Case 0 of `$eo_prog_str-substr-empty-start`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  step with Store.head_is_spec s a3 1#u32 schema.Constructor.eo_Seq as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a3 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) y1) := by
      intro y1 he
      exact hf rfl _ h_a3.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_prog_str_substr_empty_start.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_prog_str_substr_empty_start` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_prog_str_substr_empty_start.case_0 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __eo_prog_str_substr_empty_start
  unfold EoCases.__eo_prog_str_substr_empty_start.case_0
  logos_eq

theorem body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_prog_str_substr_empty_start.case_0

theorem eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__eo_prog_str_substr_empty_start x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
