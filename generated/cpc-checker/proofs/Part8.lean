module
public import $PROOFS$.Head
public import $PROOFS$.Part7
public import $CHECKER$
public import $CALC$.Logos
import all $CALC$.Logos
public import $CALC$.SmtTranslate
import all $CALC$.SmtTranslate
public import $CALC$.SmtModel
import all $CALC$.SmtModel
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

theorem case_348_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_348_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_348_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5for_5fconcat_5fpullup3.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v21 as ⟨v23, x_v23, h_v23⟩ ⟨v24, x_v24, h_v24⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v24 as ⟨v26, x_v26, h_v26⟩ ⟨v27, x_v27, h_v27⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v27 as ⟨v29, x_v29, h_v29⟩ ⟨v30, x_v30, h_v30⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_348
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v31 (by rw [he_v31]; exact empty_args) hinv1 h64 as ⟨v31, s2, hinv2, h_v31⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v30 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v21 h_v24 h_v27 h_v3 h_v6 h_v9 he_v31 hinv1 e_v31 s1 v0 v12 v15 v18 v21 v24 v27 v3 v6 v9
  pat_same v30 v31 with h_v30 h_v31 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v33, x_v33, h_v33⟩ ⟨v34, x_v34, h_v34⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v34 as ⟨v36, x_v36, h_v36⟩ ⟨v37, x_v37, h_v37⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v37 as ⟨v39, x_v39, h_v39⟩ ⟨v40, x_v40, h_v40⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v40 as ⟨v42, x_v42, h_v42⟩ ⟨v43, x_v43, h_v43⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v43 as ⟨v45, x_v45, h_v45⟩ ⟨v46, x_v46, h_v46⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_348
  step as ⟨e_v47, he_v47⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v47 (by rw [he_v47]; exact empty_args) hinv2 h64 as ⟨v47, s3, hinv3, h_v47⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v33 h_v36 h_v39 h_v42 h_v45 h_v46 dropping h_a3 h_v30 h_v31 h_v34 h_v37 h_v40 h_v43 he_v47 hinv2 e_v47 s2 v30 v31 v34 v37 v40 v43
  pat_same v46 v47 with h_v46 h_v47 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_348
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v33 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v33 (by good_tac) as ⟨v48, s4, hinv4, h_v48⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v36 h_v39 h_v42 h_v45 dropping h_v33 h_v46 h_v47 hinv3 s3 v33 v46 v47
  have hn_v48 := state_proven_nth_ne_stuck_of h_v48 (by good_tac)
  step as ⟨e_v49, he_v49⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v49 (by rw [he_v49]; rfl) h_v48 hinv4 h64 as ⟨v49, s5, hinv5, h_v49⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v36 h_v39 h_v42 h_v45 dropping h_v48 he_v49 hinv4 e_v49 s4 v48
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v36 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v36 (by good_tac) as ⟨v50, s6, hinv6, h_v50⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v39 h_v42 h_v45 h_v49 dropping h_v36 hinv5 s5 v36
  have hn_v50 := state_proven_nth_ne_stuck_of h_v50 (by good_tac)
  step as ⟨e_v51, he_v51⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v51 (by rw [he_v51]; rfl) h_v50 hinv6 h64 as ⟨v51, s7, hinv7, h_v51⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v39 h_v42 h_v45 h_v49 dropping h_v50 he_v51 hinv6 e_v51 s6 v50
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v39 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v39 (by good_tac) as ⟨v52, s8, hinv8, h_v52⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v42 h_v45 h_v49 h_v51 dropping h_v39 hinv7 s7 v39
  have hn_v52 := state_proven_nth_ne_stuck_of h_v52 (by good_tac)
  step as ⟨e_v53, he_v53⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v53 (by rw [he_v53]; rfl) h_v52 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v42 h_v45 h_v49 h_v51 dropping h_v52 he_v53 hinv8 e_v53 s8 v52
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v42 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v42 (by good_tac) as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v45 h_v49 h_v51 h_v53 dropping h_v42 hinv9 s9 v42
  have hn_v54 := state_proven_nth_ne_stuck_of h_v54 (by good_tac)
  step as ⟨e_v55, he_v55⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v55 (by rw [he_v55]; rfl) h_v54 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v45 h_v49 h_v51 h_v53 dropping h_v54 he_v55 hinv10 e_v55 s10 v54
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s11 a0 v45 _ _ hinv11 h64 (hG.rem hrem) h_a0 h_v45 (by good_tac) as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 dropping h_a0 h_v45 hinv11 s11 v45
  have hn_v56 := state_proven_nth_ne_stuck_of h_v56 (by good_tac)
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s12 e_v57 (by rw [he_v57]; rfl) h_v56 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 dropping h_v56 he_v57 hinv12 e_v57 s12 v56
  store_step with ih.eo__24eo_5fprog_5fbv_2dor_2dconcat_2dpullup3 s13 v2 v5 v8 v11 v14 v17 v20 v23 v26 v29 v49 v51 v53 v55 v57 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv13 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 h_v57 as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v23 h_v26 h_v29 h_v49 h_v5 h_v51 h_v53 h_v55 h_v57 h_v8 hinv13 s13 v11 v14 v17 v2 v20 v23 v26 v29 v49 v5 v51 v53 v55 v57 v8
  case_done hinv14 hG with h_v58 in EoCases.__eo_cmd_step_proven.case_348 using hn_v48 hn_v50 hn_v52 hn_v54 hn_v56

theorem case_349_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_349_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_349_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fxor_5fconcat_5fpullup3.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v21 as ⟨v23, x_v23, h_v23⟩ ⟨v24, x_v24, h_v24⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v24 as ⟨v26, x_v26, h_v26⟩ ⟨v27, x_v27, h_v27⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v27 as ⟨v29, x_v29, h_v29⟩ ⟨v30, x_v30, h_v30⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_349
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v31 (by rw [he_v31]; exact empty_args) hinv1 h64 as ⟨v31, s2, hinv2, h_v31⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v30 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v21 h_v24 h_v27 h_v3 h_v6 h_v9 he_v31 hinv1 e_v31 s1 v0 v12 v15 v18 v21 v24 v27 v3 v6 v9
  pat_same v30 v31 with h_v30 h_v31 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v33, x_v33, h_v33⟩ ⟨v34, x_v34, h_v34⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v34 as ⟨v36, x_v36, h_v36⟩ ⟨v37, x_v37, h_v37⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v37 as ⟨v39, x_v39, h_v39⟩ ⟨v40, x_v40, h_v40⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v40 as ⟨v42, x_v42, h_v42⟩ ⟨v43, x_v43, h_v43⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v43 as ⟨v45, x_v45, h_v45⟩ ⟨v46, x_v46, h_v46⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_349
  step as ⟨e_v47, he_v47⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v47 (by rw [he_v47]; exact empty_args) hinv2 h64 as ⟨v47, s3, hinv3, h_v47⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v33 h_v36 h_v39 h_v42 h_v45 h_v46 dropping h_a3 h_v30 h_v31 h_v34 h_v37 h_v40 h_v43 he_v47 hinv2 e_v47 s2 v30 v31 v34 v37 v40 v43
  pat_same v46 v47 with h_v46 h_v47 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_349
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v33 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v33 (by good_tac) as ⟨v48, s4, hinv4, h_v48⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v36 h_v39 h_v42 h_v45 dropping h_v33 h_v46 h_v47 hinv3 s3 v33 v46 v47
  have hn_v48 := state_proven_nth_ne_stuck_of h_v48 (by good_tac)
  step as ⟨e_v49, he_v49⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v49 (by rw [he_v49]; rfl) h_v48 hinv4 h64 as ⟨v49, s5, hinv5, h_v49⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v36 h_v39 h_v42 h_v45 dropping h_v48 he_v49 hinv4 e_v49 s4 v48
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v36 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v36 (by good_tac) as ⟨v50, s6, hinv6, h_v50⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v39 h_v42 h_v45 h_v49 dropping h_v36 hinv5 s5 v36
  have hn_v50 := state_proven_nth_ne_stuck_of h_v50 (by good_tac)
  step as ⟨e_v51, he_v51⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v51 (by rw [he_v51]; rfl) h_v50 hinv6 h64 as ⟨v51, s7, hinv7, h_v51⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v39 h_v42 h_v45 h_v49 dropping h_v50 he_v51 hinv6 e_v51 s6 v50
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v39 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v39 (by good_tac) as ⟨v52, s8, hinv8, h_v52⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v42 h_v45 h_v49 h_v51 dropping h_v39 hinv7 s7 v39
  have hn_v52 := state_proven_nth_ne_stuck_of h_v52 (by good_tac)
  step as ⟨e_v53, he_v53⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v53 (by rw [he_v53]; rfl) h_v52 hinv8 h64 as ⟨v53, s9, hinv9, h_v53⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v42 h_v45 h_v49 h_v51 dropping h_v52 he_v53 hinv8 e_v53 s8 v52
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v42 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v42 (by good_tac) as ⟨v54, s10, hinv10, h_v54⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v45 h_v49 h_v51 h_v53 dropping h_v42 hinv9 s9 v42
  have hn_v54 := state_proven_nth_ne_stuck_of h_v54 (by good_tac)
  step as ⟨e_v55, he_v55⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v55 (by rw [he_v55]; rfl) h_v54 hinv10 h64 as ⟨v55, s11, hinv11, h_v55⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v45 h_v49 h_v51 h_v53 dropping h_v54 he_v55 hinv10 e_v55 s10 v54
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s11 a0 v45 _ _ hinv11 h64 (hG.rem hrem) h_a0 h_v45 (by good_tac) as ⟨v56, s12, hinv12, h_v56⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 dropping h_a0 h_v45 hinv11 s11 v45
  have hn_v56 := state_proven_nth_ne_stuck_of h_v56 (by good_tac)
  step as ⟨e_v57, he_v57⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s12 e_v57 (by rw [he_v57]; rfl) h_v56 hinv12 h64 as ⟨v57, s13, hinv13, h_v57⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 dropping h_v56 he_v57 hinv12 e_v57 s12 v56
  store_step with ih.eo__24eo_5fprog_5fbv_2dxor_2dconcat_2dpullup3 s13 v2 v5 v8 v11 v14 v17 v20 v23 v26 v29 v49 v51 v53 v55 v57 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv13 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v29 h_v49 h_v51 h_v53 h_v55 h_v57 as ⟨v58, s14, hinv14, h_v58⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v23 h_v26 h_v29 h_v49 h_v5 h_v51 h_v53 h_v55 h_v57 h_v8 hinv13 s13 v11 v14 v17 v2 v20 v23 v26 v29 v49 v5 v51 v53 v55 v57 v8
  case_done hinv14 hG with h_v58 in EoCases.__eo_cmd_step_proven.case_349 using hn_v48 hn_v50 hn_v52 hn_v54 hn_v56

theorem case_350_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_350_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_350_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fxor_5fduplicate.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_350
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_350
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_350
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_350
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_350
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_350
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fbv_2dxor_2dduplicate s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_350 using hn_v12

theorem case_351_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_351_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_351_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fxor_5fones.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_351
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_351
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_351
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_351
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_351
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_351
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_351
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_351
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fbv_2dxor_2dones s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_351 using hn_v18

theorem case_352_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_352_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_352_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fxor_5fnot.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_352
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_352
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_352
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_352
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_352
  store_step with ih.eo__24eo_5fprog_5fbv_2dxor_2dnot s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_352 using

theorem case_353_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_353_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_353_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fnot_5fidemp.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_353
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_353
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_353
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_353
  store_step with ih.eo__24eo_5fprog_5fbv_2dnot_2didemp s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_353 using

theorem case_354_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_354_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_354_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fult_5fzero_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_354
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_354
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_354
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_354
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_354
  store_step with ih.eo__24eo_5fprog_5fbv_2dult_2dzero_2d1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_354 using

theorem case_355_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_355_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_355_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fult_5fzero_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_355
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_355
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_355
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_355
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_355
  store_step with ih.eo__24eo_5fprog_5fbv_2dult_2dzero_2d2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_355 using

theorem case_356_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_356_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_356_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fult_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_356
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_356
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_356
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_356
  store_step with ih.eo__24eo_5fprog_5fbv_2dult_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_356 using

theorem case_357_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_357_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_357_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5flt_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_357
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_357
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_357
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_357
  store_step with ih.eo__24eo_5fprog_5fbv_2dlt_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_357 using

theorem case_358_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_358_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_358_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fule_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_358
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_358
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_358
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_358
  store_step with ih.eo__24eo_5fprog_5fbv_2dule_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_358 using

theorem case_359_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_359_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_359_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fule_5fzero.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_359
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_359
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_359
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_359
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_359
  store_step with ih.eo__24eo_5fprog_5fbv_2dule_2dzero s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_359 using

theorem case_360_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_360_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_360_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fzero_5fule.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_360
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_360
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_360
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_360
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_360
  store_step with ih.eo__24eo_5fprog_5fbv_2dzero_2dule s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_360 using

theorem case_361_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_361_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_361_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsle_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_361
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_361
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_361
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_361
  store_step with ih.eo__24eo_5fprog_5fbv_2dsle_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_361 using

theorem case_362_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_362_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_362_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fule_5fmax.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_362
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_362
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_362
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_362
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_362
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_362
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_362
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 he_v17 hinv2 e_v17 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_362
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fbv_2dule_2dmax s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_362 using hn_v18 hn_v20

theorem case_363_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_363_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_363_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fnot_5fult.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_363
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_363
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_363
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_363
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_363
  store_step with ih.eo__24eo_5fprog_5fbv_2dnot_2dult s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_363 using

theorem case_364_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_364_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_364_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fmult_5fpow2_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_364
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v22 (by rw [he_v22]; exact empty_args) hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 he_v22 hinv1 e_v22 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_364
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_364
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v32 (by rw [he_v32]; exact empty_args) hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v21 h_v22 h_v25 h_v28 he_v32 hinv2 e_v32 s2 v21 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_364
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v33, s4, hinv4, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v24 h_v31 h_v32 hinv3 s3 v24 v31 v32
  have hn_v33 := state_proven_nth_ne_stuck_of h_v33 (by good_tac)
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v34 (by rw [he_v34]; rfl) h_v33 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v33 he_v34 hinv4 e_v34 s4 v33
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v27 hinv5 s5 v27
  have hn_v35 := state_proven_nth_ne_stuck_of h_v35 (by good_tac)
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v36 (by rw [he_v36]; rfl) h_v35 hinv6 h64 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v35 he_v36 hinv6 e_v36 s6 v35
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v37, s8, hinv8, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_a0 h_v30 hinv7 s7 v30
  have hn_v37 := state_proven_nth_ne_stuck_of h_v37 (by good_tac)
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v38 (by rw [he_v38]; rfl) h_v37 hinv8 h64 as ⟨v38, s9, hinv9, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_v37 he_v38 hinv8 e_v38 s8 v37
  store_step with ih.eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d1 s9 v2 v5 v8 v11 v14 v17 v20 v34 v36 v38 _ _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 h_v38 as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v34 h_v36 h_v38 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v20 v34 v36 v38 v5 v8
  case_done hinv10 hG with h_v39 in EoCases.__eo_cmd_step_proven.case_364 using hn_v33 hn_v35 hn_v37

theorem case_365_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_365_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_365_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fmult_5fpow2_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_365
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v22 (by rw [he_v22]; exact empty_args) hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 he_v22 hinv1 e_v22 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_365
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_365
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v32 (by rw [he_v32]; exact empty_args) hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v21 h_v22 h_v25 h_v28 he_v32 hinv2 e_v32 s2 v21 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_365
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v33, s4, hinv4, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v24 h_v31 h_v32 hinv3 s3 v24 v31 v32
  have hn_v33 := state_proven_nth_ne_stuck_of h_v33 (by good_tac)
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v34 (by rw [he_v34]; rfl) h_v33 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v33 he_v34 hinv4 e_v34 s4 v33
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v27 hinv5 s5 v27
  have hn_v35 := state_proven_nth_ne_stuck_of h_v35 (by good_tac)
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v36 (by rw [he_v36]; rfl) h_v35 hinv6 h64 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v35 he_v36 hinv6 e_v36 s6 v35
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v37, s8, hinv8, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_a0 h_v30 hinv7 s7 v30
  have hn_v37 := state_proven_nth_ne_stuck_of h_v37 (by good_tac)
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v38 (by rw [he_v38]; rfl) h_v37 hinv8 h64 as ⟨v38, s9, hinv9, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_v37 he_v38 hinv8 e_v38 s8 v37
  store_step with ih.eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2 s9 v2 v5 v8 v11 v14 v17 v20 v34 v36 v38 _ _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 h_v38 as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v34 h_v36 h_v38 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v20 v34 v36 v38 v5 v8
  case_done hinv10 hG with h_v39 in EoCases.__eo_cmd_step_proven.case_365 using hn_v33 hn_v35 hn_v37

theorem case_366_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_366_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_366_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fmult_5fpow2_5f2b.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_366
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_366
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_366
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v26 (by rw [he_v26]; exact empty_args) hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 he_v26 hinv2 e_v26 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_366
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v18 h_v25 h_v26 hinv3 s3 v18 v25 v26
  have hn_v27 := state_proven_nth_ne_stuck_of h_v27 (by good_tac)
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v28 (by rw [he_v28]; rfl) h_v27 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v27 he_v28 hinv4 e_v28 s4 v27
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v21 hinv5 s5 v21
  have hn_v29 := state_proven_nth_ne_stuck_of h_v29 (by good_tac)
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v30 (by rw [he_v30]; rfl) h_v29 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v29 he_v30 hinv6 e_v30 s6 v29
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v24 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_a0 h_v24 hinv7 s7 v24
  have hn_v31 := state_proven_nth_ne_stuck_of h_v31 (by good_tac)
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v32 (by rw [he_v32]; rfl) h_v31 hinv8 h64 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_v31 he_v32 hinv8 e_v32 s8 v31
  store_step with ih.eo__24eo_5fprog_5fbv_2dmult_2dpow2_2d2b s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_366 using hn_v27 hn_v29 hn_v31

theorem case_367_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_367_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_367_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fmult_5fleading_5fbit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v21 as ⟨v23, x_v23, h_v23⟩ ⟨v24, x_v24, h_v24⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v24 as ⟨v26, x_v26, h_v26⟩ ⟨v27, x_v27, h_v27⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_367
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v28 (by rw [he_v28]; exact empty_args) hinv1 h64 as ⟨v28, s2, hinv2, h_v28⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v27 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v21 h_v24 h_v3 h_v6 h_v9 he_v28 hinv1 e_v28 s1 v0 v12 v15 v18 v21 v24 v3 v6 v9
  pat_same v27 v28 with h_v27 h_v28 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v31 as ⟨v33, x_v33, h_v33⟩ ⟨v34, x_v34, h_v34⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v34 as ⟨v36, x_v36, h_v36⟩ ⟨v37, x_v37, h_v37⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v37 as ⟨v39, x_v39, h_v39⟩ ⟨v40, x_v40, h_v40⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v40 as ⟨v42, x_v42, h_v42⟩ ⟨v43, x_v43, h_v43⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v43 as ⟨v45, x_v45, h_v45⟩ ⟨v46, x_v46, h_v46⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v46 as ⟨v48, x_v48, h_v48⟩ ⟨v49, x_v49, h_v49⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_367
  step as ⟨e_v50, he_v50⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v50 (by rw [he_v50]; exact empty_args) hinv2 h64 as ⟨v50, s3, hinv3, h_v50⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v30 h_v33 h_v36 h_v39 h_v42 h_v45 h_v48 h_v49 dropping h_a3 h_v27 h_v28 h_v31 h_v34 h_v37 h_v40 h_v43 h_v46 he_v50 hinv2 e_v50 s2 v27 v28 v31 v34 v37 v40 v43 v46
  pat_same v49 v50 with h_v49 h_v50 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_367
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v30 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v51, s4, hinv4, h_v51⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v33 h_v36 h_v39 h_v42 h_v45 h_v48 dropping h_v30 h_v49 h_v50 hinv3 s3 v30 v49 v50
  have hn_v51 := state_proven_nth_ne_stuck_of h_v51 (by good_tac)
  step as ⟨e_v52, he_v52⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v52 (by rw [he_v52]; rfl) h_v51 hinv4 h64 as ⟨v52, s5, hinv5, h_v52⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v33 h_v36 h_v39 h_v42 h_v45 h_v48 dropping h_v51 he_v52 hinv4 e_v52 s4 v51
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v33 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v33 (by good_tac) as ⟨v53, s6, hinv6, h_v53⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v36 h_v39 h_v42 h_v45 h_v48 h_v52 dropping h_v33 hinv5 s5 v33
  have hn_v53 := state_proven_nth_ne_stuck_of h_v53 (by good_tac)
  step as ⟨e_v54, he_v54⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v54 (by rw [he_v54]; rfl) h_v53 hinv6 h64 as ⟨v54, s7, hinv7, h_v54⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v36 h_v39 h_v42 h_v45 h_v48 h_v52 dropping h_v53 he_v54 hinv6 e_v54 s6 v53
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v36 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v36 (by good_tac) as ⟨v55, s8, hinv8, h_v55⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v39 h_v42 h_v45 h_v48 h_v52 h_v54 dropping h_v36 hinv7 s7 v36
  have hn_v55 := state_proven_nth_ne_stuck_of h_v55 (by good_tac)
  step as ⟨e_v56, he_v56⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v56 (by rw [he_v56]; rfl) h_v55 hinv8 h64 as ⟨v56, s9, hinv9, h_v56⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v39 h_v42 h_v45 h_v48 h_v52 h_v54 dropping h_v55 he_v56 hinv8 e_v56 s8 v55
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v39 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v39 (by good_tac) as ⟨v57, s10, hinv10, h_v57⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v42 h_v45 h_v48 h_v52 h_v54 h_v56 dropping h_v39 hinv9 s9 v39
  have hn_v57 := state_proven_nth_ne_stuck_of h_v57 (by good_tac)
  step as ⟨e_v58, he_v58⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v58 (by rw [he_v58]; rfl) h_v57 hinv10 h64 as ⟨v58, s11, hinv11, h_v58⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v42 h_v45 h_v48 h_v52 h_v54 h_v56 dropping h_v57 he_v58 hinv10 e_v58 s10 v57
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s11 a0 v42 _ _ hinv11 h64 (hG.rem hrem) h_a0 h_v42 (by good_tac) as ⟨v59, s12, hinv12, h_v59⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v45 h_v48 h_v52 h_v54 h_v56 h_v58 dropping h_v42 hinv11 s11 v42
  have hn_v59 := state_proven_nth_ne_stuck_of h_v59 (by good_tac)
  step as ⟨e_v60, he_v60⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s12 e_v60 (by rw [he_v60]; rfl) h_v59 hinv12 h64 as ⟨v60, s13, hinv13, h_v60⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v45 h_v48 h_v52 h_v54 h_v56 h_v58 dropping h_v59 he_v60 hinv12 e_v60 s12 v59
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s13 a0 v45 _ _ hinv13 h64 (hG.rem hrem) h_a0 h_v45 (by good_tac) as ⟨v61, s14, hinv14, h_v61⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v48 h_v52 h_v54 h_v56 h_v58 h_v60 dropping h_v45 hinv13 s13 v45
  have hn_v61 := state_proven_nth_ne_stuck_of h_v61 (by good_tac)
  step as ⟨e_v62, he_v62⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s14 e_v62 (by rw [he_v62]; rfl) h_v61 hinv14 h64 as ⟨v62, s15, hinv15, h_v62⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v48 h_v52 h_v54 h_v56 h_v58 h_v60 dropping h_v61 he_v62 hinv14 e_v62 s14 v61
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s15 a0 v48 _ _ hinv15 h64 (hG.rem hrem) h_a0 h_v48 (by good_tac) as ⟨v63, s16, hinv16, h_v63⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v52 h_v54 h_v56 h_v58 h_v60 h_v62 dropping h_a0 h_v48 hinv15 s15 v48
  have hn_v63 := state_proven_nth_ne_stuck_of h_v63 (by good_tac)
  step as ⟨e_v64, he_v64⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s16 e_v64 (by rw [he_v64]; rfl) h_v63 hinv16 h64 as ⟨v64, s17, hinv17, h_v64⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v52 h_v54 h_v56 h_v58 h_v60 h_v62 dropping h_v63 he_v64 hinv16 e_v64 s16 v63
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dmult_2dleading_2dbit s17 v2 v5 v8 v11 v14 v17 v20 v23 v26 v52 v54 v56 v58 v60 v62 v64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv17 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v23 h_v26 h_v52 h_v54 h_v56 h_v58 h_v60 h_v62 h_v64 as ⟨v65, s18, hinv18, h_v65⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v23 h_v26 h_v5 h_v52 h_v54 h_v56 h_v58 h_v60 h_v62 h_v64 h_v8 hinv17 s17 v11 v14 v17 v2 v20 v23 v26 v5 v52 v54 v56 v58 v60 v62 v64 v8
  case_done hinv18 hG with h_v65 in EoCases.__eo_cmd_step_proven.case_367 using hn_v51 hn_v53 hn_v55 hn_v57 hn_v59 hn_v61 hn_v63

theorem case_368_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_368_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_368_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fudiv_5fpow2_5fnot_5fone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_368
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_368
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_368
  step as ⟨e_v29, he_v29⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v29 (by rw [he_v29]; exact empty_args) hinv2 h64 as ⟨v29, s3, hinv3, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v27 h_v28 dropping h_a3 h_v15 h_v16 h_v19 h_v22 h_v25 he_v29 hinv2 e_v29 s2 v15 v16 v19 v22 v25
  pat_same v28 v29 with h_v28 h_v29 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_368
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 h_v27 dropping h_v18 h_v28 h_v29 hinv3 s3 v18 v28 v29
  have hn_v30 := state_proven_nth_ne_stuck_of h_v30 (by good_tac)
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v31 (by rw [he_v31]; rfl) h_v30 hinv4 h64 as ⟨v31, s5, hinv5, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 h_v27 dropping h_v30 he_v31 hinv4 e_v31 s4 v30
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v32, s6, hinv6, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v27 h_v31 dropping h_v21 hinv5 s5 v21
  have hn_v32 := state_proven_nth_ne_stuck_of h_v32 (by good_tac)
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v33 (by rw [he_v33]; rfl) h_v32 hinv6 h64 as ⟨v33, s7, hinv7, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v27 h_v31 dropping h_v32 he_v33 hinv6 e_v33 s6 v32
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v24 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v34, s8, hinv8, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v27 h_v31 h_v33 dropping h_v24 hinv7 s7 v24
  have hn_v34 := state_proven_nth_ne_stuck_of h_v34 (by good_tac)
  step as ⟨e_v35, he_v35⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v35 (by rw [he_v35]; rfl) h_v34 hinv8 h64 as ⟨v35, s9, hinv9, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v27 h_v31 h_v33 dropping h_v34 he_v35 hinv8 e_v35 s8 v34
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v27 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v36, s10, hinv10, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 dropping h_a0 h_v27 hinv9 s9 v27
  have hn_v36 := state_proven_nth_ne_stuck_of h_v36 (by good_tac)
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v37 (by rw [he_v37]; rfl) h_v36 hinv10 h64 as ⟨v37, s11, hinv11, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 dropping h_v36 he_v37 hinv10 e_v37 s10 v36
  store_step with ih.eo__24eo_5fprog_5fbv_2dudiv_2dpow2_2dnot_2done s11 v2 v5 v8 v11 v14 v31 v33 v35 v37 _ _ _ _ _ _ _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 h_v37 as ⟨v38, s12, hinv12, h_v38⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v31 h_v33 h_v35 h_v37 h_v5 h_v8 hinv11 s11 v11 v14 v2 v31 v33 v35 v37 v5 v8
  case_done hinv12 hG with h_v38 in EoCases.__eo_cmd_step_proven.case_368 using hn_v30 hn_v32 hn_v34 hn_v36

theorem case_369_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_369_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_369_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fudiv_5fzero.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_369
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_369
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_369
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_369
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_369
  store_step with ih.eo__24eo_5fprog_5fbv_2dudiv_2dzero s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_369 using

theorem case_370_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_370_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_370_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fudiv_5fone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_370
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_370
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_370
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_370
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_370
  store_step with ih.eo__24eo_5fprog_5fbv_2dudiv_2done s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_370 using

theorem case_371_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_371_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_371_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5furem_5fpow2_5fnot_5fone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_371
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_371
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_371
  step as ⟨e_v29, he_v29⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v29 (by rw [he_v29]; exact empty_args) hinv2 h64 as ⟨v29, s3, hinv3, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v27 h_v28 dropping h_a3 h_v15 h_v16 h_v19 h_v22 h_v25 he_v29 hinv2 e_v29 s2 v15 v16 v19 v22 v25
  pat_same v28 v29 with h_v28 h_v29 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_371
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 h_v27 dropping h_v18 h_v28 h_v29 hinv3 s3 v18 v28 v29
  have hn_v30 := state_proven_nth_ne_stuck_of h_v30 (by good_tac)
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v31 (by rw [he_v31]; rfl) h_v30 hinv4 h64 as ⟨v31, s5, hinv5, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 h_v27 dropping h_v30 he_v31 hinv4 e_v31 s4 v30
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v32, s6, hinv6, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v27 h_v31 dropping h_v21 hinv5 s5 v21
  have hn_v32 := state_proven_nth_ne_stuck_of h_v32 (by good_tac)
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v33 (by rw [he_v33]; rfl) h_v32 hinv6 h64 as ⟨v33, s7, hinv7, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v27 h_v31 dropping h_v32 he_v33 hinv6 e_v33 s6 v32
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v24 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v34, s8, hinv8, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v27 h_v31 h_v33 dropping h_v24 hinv7 s7 v24
  have hn_v34 := state_proven_nth_ne_stuck_of h_v34 (by good_tac)
  step as ⟨e_v35, he_v35⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v35 (by rw [he_v35]; rfl) h_v34 hinv8 h64 as ⟨v35, s9, hinv9, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v27 h_v31 h_v33 dropping h_v34 he_v35 hinv8 e_v35 s8 v34
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v27 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v36, s10, hinv10, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 dropping h_a0 h_v27 hinv9 s9 v27
  have hn_v36 := state_proven_nth_ne_stuck_of h_v36 (by good_tac)
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v37 (by rw [he_v37]; rfl) h_v36 hinv10 h64 as ⟨v37, s11, hinv11, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 dropping h_v36 he_v37 hinv10 e_v37 s10 v36
  store_step with ih.eo__24eo_5fprog_5fbv_2durem_2dpow2_2dnot_2done s11 v2 v5 v8 v11 v14 v31 v33 v35 v37 _ _ _ _ _ _ _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v31 h_v33 h_v35 h_v37 as ⟨v38, s12, hinv12, h_v38⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v31 h_v33 h_v35 h_v37 h_v5 h_v8 hinv11 s11 v11 v14 v2 v31 v33 v35 v37 v5 v8
  case_done hinv12 hG with h_v38 in EoCases.__eo_cmd_step_proven.case_371 using hn_v30 hn_v32 hn_v34 hn_v36

theorem case_372_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_372_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_372_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5furem_5fone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_372
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_372
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_372
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_372
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_372
  store_step with ih.eo__24eo_5fprog_5fbv_2durem_2done s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_372 using

theorem case_373_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_373_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_373_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5furem_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_373
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_373
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_373
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_373
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_373
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_373
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fbv_2durem_2dself s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_373 using hn_v12

theorem case_374_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_374_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_374_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fshl_5fzero.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_374
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_374
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_374
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_374
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_374
  store_step with ih.eo__24eo_5fprog_5fbv_2dshl_2dzero s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_374 using

theorem case_375_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_375_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_375_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5flshr_5fzero.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_375
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_375
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_375
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_375
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_375
  store_step with ih.eo__24eo_5fprog_5fbv_2dlshr_2dzero s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_375 using

theorem case_376_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_376_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_376_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fashr_5fzero.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_376
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_376
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_376
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_376
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_376
  store_step with ih.eo__24eo_5fprog_5fbv_2dashr_2dzero s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_376 using

theorem case_377_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_377_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_377_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fugt_5furem.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_377
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_377
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_377
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_377
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_377
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_377
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_377
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fbv_2dugt_2durem s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_377 using hn_v15

theorem case_378_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_378_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_378_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fult_5fone.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_378
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_378
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_378
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_378
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_378
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_378
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fbv_2dult_2done s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_378 using hn_v12

theorem case_379_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_379_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_379_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fmerge_5fsign_5fextend_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_379
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_379
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_379
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_379
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_379
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_379
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_379
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_379
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d1 s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_379 using hn_v18

theorem case_380_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_380_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_380_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fmerge_5fsign_5fextend_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_380
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_380
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_380
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v20 (by rw [he_v20]; exact empty_args) hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 he_v20 hinv2 e_v20 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_380
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fbv_2dmerge_2dsign_2dextend_2d2 s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_380 using hn_v21 hn_v23

theorem case_381_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_381_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_381_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5feq_5fconst_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_381
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v22 (by rw [he_v22]; exact empty_args) hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 he_v22 hinv1 e_v22 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_381
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_381
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v32 (by rw [he_v32]; exact empty_args) hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v21 h_v22 h_v25 h_v28 he_v32 hinv2 e_v32 s2 v21 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_381
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v33, s4, hinv4, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v24 h_v31 h_v32 hinv3 s3 v24 v31 v32
  have hn_v33 := state_proven_nth_ne_stuck_of h_v33 (by good_tac)
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v34 (by rw [he_v34]; rfl) h_v33 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v33 he_v34 hinv4 e_v34 s4 v33
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v27 hinv5 s5 v27
  have hn_v35 := state_proven_nth_ne_stuck_of h_v35 (by good_tac)
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v36 (by rw [he_v36]; rfl) h_v35 hinv6 h64 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v35 he_v36 hinv6 e_v36 s6 v35
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v37, s8, hinv8, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_a0 h_v30 hinv7 s7 v30
  have hn_v37 := state_proven_nth_ne_stuck_of h_v37 (by good_tac)
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v38 (by rw [he_v38]; rfl) h_v37 hinv8 h64 as ⟨v38, s9, hinv9, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_v37 he_v38 hinv8 e_v38 s8 v37
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2deq_2dconst_2d1 s9 v2 v5 v8 v11 v14 v17 v20 v34 v36 v38 _ _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 h_v38 as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v34 h_v36 h_v38 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v20 v34 v36 v38 v5 v8
  case_done hinv10 hG with h_v39 in EoCases.__eo_cmd_step_proven.case_381 using hn_v33 hn_v35 hn_v37

theorem case_382_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_382_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_382_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5feq_5fconst_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_382
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v22 (by rw [he_v22]; exact empty_args) hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 he_v22 hinv1 e_v22 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_382
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_382
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v32 (by rw [he_v32]; exact empty_args) hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v21 h_v22 h_v25 h_v28 he_v32 hinv2 e_v32 s2 v21 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_382
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v33, s4, hinv4, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v24 h_v31 h_v32 hinv3 s3 v24 v31 v32
  have hn_v33 := state_proven_nth_ne_stuck_of h_v33 (by good_tac)
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v34 (by rw [he_v34]; rfl) h_v33 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 dropping h_v33 he_v34 hinv4 e_v34 s4 v33
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v27 hinv5 s5 v27
  have hn_v35 := state_proven_nth_ne_stuck_of h_v35 (by good_tac)
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v36 (by rw [he_v36]; rfl) h_v35 hinv6 h64 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v34 dropping h_v35 he_v36 hinv6 e_v36 s6 v35
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v37, s8, hinv8, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_a0 h_v30 hinv7 s7 v30
  have hn_v37 := state_proven_nth_ne_stuck_of h_v37 (by good_tac)
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v38 (by rw [he_v38]; rfl) h_v37 hinv8 h64 as ⟨v38, s9, hinv9, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 dropping h_v37 he_v38 hinv8 e_v38 s8 v37
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2deq_2dconst_2d2 s9 v2 v5 v8 v11 v14 v17 v20 v34 v36 v38 _ _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 h_v38 as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v34 h_v36 h_v38 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v20 v34 v36 v38 v5 v8
  case_done hinv10 hG with h_v39 in EoCases.__eo_cmd_step_proven.case_382 using hn_v33 hn_v35 hn_v37

theorem case_383_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_383_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_383_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fzero_5fextend_5fult_5fconst_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_383
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_383
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_383
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_383
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d1 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_383 using hn_v24 hn_v26

theorem case_384_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_384_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_384_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fzero_5fextend_5fult_5fconst_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_384
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_384
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_384
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_384
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fbv_2dzero_2dextend_2dult_2dconst_2d2 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_384 using hn_v24 hn_v26

theorem case_385_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_385_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_385_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5fult_5fconst_5f1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_385
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_385
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_385
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_385
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2dult_2dconst_2d1 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_385 using hn_v24 hn_v26

theorem case_386_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_386_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_386_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5fult_5fconst_5f2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_386
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_386
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_386
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v26 (by rw [he_v26]; exact empty_args) hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 he_v26 hinv2 e_v26 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_386
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v18 h_v25 h_v26 hinv3 s3 v18 v25 v26
  have hn_v27 := state_proven_nth_ne_stuck_of h_v27 (by good_tac)
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v28 (by rw [he_v28]; rfl) h_v27 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v27 he_v28 hinv4 e_v28 s4 v27
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v21 hinv5 s5 v21
  have hn_v29 := state_proven_nth_ne_stuck_of h_v29 (by good_tac)
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v30 (by rw [he_v30]; rfl) h_v29 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v29 he_v30 hinv6 e_v30 s6 v29
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v24 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_a0 h_v24 hinv7 s7 v24
  have hn_v31 := state_proven_nth_ne_stuck_of h_v31 (by good_tac)
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v32 (by rw [he_v32]; rfl) h_v31 hinv8 h64 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_v31 he_v32 hinv8 e_v32 s8 v31
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2dult_2dconst_2d2 s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_386 using hn_v27 hn_v29 hn_v31

theorem case_387_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_387_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_387_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5fult_5fconst_5f3.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_387
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_387
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_387
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_387
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2dult_2dconst_2d3 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_387 using hn_v24 hn_v26

theorem case_388_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_388_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_388_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fsign_5fextend_5fult_5fconst_5f4.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_388
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_388
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_388
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v26 (by rw [he_v26]; exact empty_args) hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 he_v26 hinv2 e_v26 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_388
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v18 h_v25 h_v26 hinv3 s3 v18 v25 v26
  have hn_v27 := state_proven_nth_ne_stuck_of h_v27 (by good_tac)
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v28 (by rw [he_v28]; rfl) h_v27 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 h_v24 dropping h_v27 he_v28 hinv4 e_v28 s4 v27
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v21 hinv5 s5 v21
  have hn_v29 := state_proven_nth_ne_stuck_of h_v29 (by good_tac)
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v30 (by rw [he_v30]; rfl) h_v29 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v24 h_v28 dropping h_v29 he_v30 hinv6 e_v30 s6 v29
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v24 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_a0 h_v24 hinv7 s7 v24
  have hn_v31 := state_proven_nth_ne_stuck_of h_v31 (by good_tac)
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v32 (by rw [he_v32]; rfl) h_v31 hinv8 h64 as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 dropping h_v31 he_v32 hinv8 e_v32 s8 v31
  store_step with ih.eo__24eo_5fprog_5fbv_2dsign_2dextend_2dult_2dconst_2d4 s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_388 using hn_v27 hn_v29 hn_v31

theorem case_389_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_389_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_389_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5feq_5fsingleton_5femp.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_389
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_389
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_389
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_389
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_389
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_389
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_389
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2deq_2dsingleton_2demp s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_389 using hn_v15

theorem case_390_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_390_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_390_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5fsingleton.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_390
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_390
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_390
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_390
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_390
  store_step with ih.eo__24eo_5fprog_5fsets_2dmember_2dsingleton s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_390 using

theorem case_391_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_391_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_391_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5femp.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_391
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_391
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_391
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_391
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_391
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_391
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_391
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dmember_2demp s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_391 using hn_v15

theorem case_392_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_392_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_392_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fsubset_5felim.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_392
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_392
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_392
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_392
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_392
  store_step with ih.eo__24eo_5fprog_5fsets_2dsubset_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_392 using

theorem case_393_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_393_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_393_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finsert_5felim.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_393
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_393
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_393
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_393
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_393
  store_step with ih.eo__24eo_5fprog_5fsets_2dinsert_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_393 using

theorem case_394_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_394_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_394_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5fcomm.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_394
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_394
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_394
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_394
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_394
  store_step with ih.eo__24eo_5fprog_5fsets_2dunion_2dcomm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_394 using

theorem case_395_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_395_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_395_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5fcomm.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_395
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_395
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_395
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_395
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_395
  store_step with ih.eo__24eo_5fprog_5fsets_2dinter_2dcomm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_395 using

theorem case_396_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_396_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_396_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_396
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_396
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_396
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_396
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_396
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_396
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_396
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dinter_2demp1 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_396 using hn_v15

theorem case_397_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_397_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_397_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_397
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_397
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_397
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_397
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_397
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_397
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_397
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dinter_2demp2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_397 using hn_v15

theorem case_398_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_398_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_398_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_398
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_398
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_398
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_398
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_398
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_398
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_398
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dminus_2demp1 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_398 using hn_v15

theorem case_399_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_399_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_399_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_399
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_399
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_399
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_399
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_399
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_399
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_399
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dminus_2demp2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_399 using hn_v15

theorem case_400_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_400_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_400_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_400
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_400
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_400
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_400
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_400
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_400
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_400
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dunion_2demp1 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_400 using hn_v15

theorem case_401_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_401_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_401_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_401
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_401
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_401
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_401
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_401
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_401
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_401
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fsets_2dunion_2demp2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_401 using hn_v15

theorem case_402_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_402_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_402_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5fmember.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_402
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_402
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_402
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_402
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_402
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv2 e_v11 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_402
  store_step with ih.eo__24eo_5fprog_5fsets_2dinter_2dmember s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_402 using

theorem case_403_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_403_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_403_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5fmember.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_403
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_403
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_403
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_403
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_403
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv2 e_v11 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_403
  store_step with ih.eo__24eo_5fprog_5fsets_2dminus_2dmember s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_403 using

theorem case_404_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_404_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_404_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5fmember.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_404
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_404
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_404
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_404
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_404
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv2 e_v11 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_404
  store_step with ih.eo__24eo_5fprog_5fsets_2dunion_2dmember s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_404 using

theorem case_405_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_405_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_405_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fchoose_5fsingleton.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_405
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_405
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_405
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_405
  store_step with ih.eo__24eo_5fprog_5fsets_2dchoose_2dsingleton s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_405 using

theorem case_406_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_406_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_406_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_406
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_406
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_406
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_406
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_406
  store_step with ih.eo__24eo_5fprog_5fsets_2dminus_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_406 using

theorem case_407_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_407_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_407_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_407
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_407
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_407
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_407
  store_step with ih.eo__24eo_5fprog_5fsets_2dunion_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_407 using

theorem case_408_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_408_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_408_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5fself.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_408
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_408
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_408
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_408
  store_step with ih.eo__24eo_5fprog_5fsets_2dinter_2dself s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_408 using

theorem case_409_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_409_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_409_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fis_5fempty_5felim.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_409
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_409
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_409
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_409
  step as ⟨e_v8, he_v8⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v8 (by rw [he_v8]; exact empty_args) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_409
  store_step with ih.eo__24eo_5fprog_5fsets_2dis_2dempty_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_409 using

theorem case_410_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_410_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_410_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fis_5fsingleton_5felim.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_410
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_410
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v4 (by rw [he_v4]; exact empty_args) hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 he_v4 hinv1 e_v4 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_410
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v5 (by rw [he_v5]; exact empty_args) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_410
  store_step with ih.eo__24eo_5fprog_5fsets_2dis_2dsingleton_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_410 using

theorem case_411_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_411_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_411_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5fctn_5ffalse.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_411
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_411
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_411
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_411
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_411
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_411
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_411
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_411
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2dctn_2dfalse s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_411 using hn_v18

theorem case_412_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_412_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_412_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5fctn_5ffull_5ffalse1.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_412
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_412
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_412
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_412
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_412
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_412
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2dctn_2dfull_2dfalse1 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_412 using hn_v12

theorem case_413_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_413_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_413_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5fctn_5ffull_5ffalse2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_413
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_413
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_413
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_413
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_413
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_413
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2dctn_2dfull_2dfalse2 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_413 using hn_v12

theorem case_414_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_414_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_414_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5flen_5ffalse.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_414
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_414
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_414
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v7 (by rw [he_v7]; exact empty_args) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 he_v7 hinv1 e_v7 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_414
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_414
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 he_v11 hinv2 e_v11 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_414
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2dlen_2dfalse s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_414 using hn_v12

theorem case_415_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_415_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_415_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstr.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_415
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_415
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_415
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_415
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_415
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_415
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_415
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstr s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_415 using hn_v15

theorem case_416_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_416_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_416_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_416
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_416
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_416
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_416
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_416
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_416
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_416
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_416
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2drange s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_416 using hn_v18

theorem case_417_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_417_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_417_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_417
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_417
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_417
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_417
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_417
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_417
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_417
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_417
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_417 using hn_v18

theorem case_418_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_418_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_418_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_418
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_418
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_418
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_418
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_418
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_418
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_418
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 he_v17 hinv2 e_v17 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_418
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dempty_2dstart_2dneg s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_418 using hn_v18

theorem case_419_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_419_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_419_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_419
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v19 (by rw [he_v19]; exact empty_args) hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 he_v19 hinv1 e_v19 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_419
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_419
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v21 h_v22 dropping h_a3 h_v18 h_v19 he_v23 hinv2 e_v23 s2 v18 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_419
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v21 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 dropping h_a0 h_v21 h_v22 h_v23 hinv3 s3 v21 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dsubstr_2dstart_2dgeq_2dlen s5 v2 v5 v8 v11 v14 v17 v25 _ _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v25 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v25 h_v5 h_v8 hinv5 s5 v11 v14 v17 v2 v25 v5 v8
  case_done hinv6 hG with h_v26 in EoCases.__eo_cmd_step_proven.case_419 using hn_v24

theorem case_420_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_420_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_420_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5feq_5fempty.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_420
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_420
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_420
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v21 h_v22 dropping h_a3 h_v12 h_v13 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v12 v13 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_420
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 h_v21 dropping h_v15 h_v22 h_v23 hinv3 s3 v15 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v21 h_v25 dropping h_v18 hinv5 s5 v18
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v21 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v21 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 dropping h_a0 h_v21 hinv7 s7 v21
  have hn_v28 := state_proven_nth_ne_stuck_of h_v28 (by good_tac)
  step as ⟨e_v29, he_v29⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v29 (by rw [he_v29]; rfl) h_v28 hinv8 h64 as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 dropping h_v28 he_v29 hinv8 e_v29 s8 v28
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty s9 v2 v5 v8 v11 v25 v27 v29 _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 h_v29 as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying dropping h_v11 h_v2 h_v25 h_v27 h_v29 h_v5 h_v8 hinv9 s9 v11 v2 v25 v27 v29 v5 v8
  case_done hinv10 hG with h_v30 in EoCases.__eo_cmd_step_proven.case_420 using hn_v24 hn_v26 hn_v28

theorem case_421_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_421_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_421_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fz_5feq_5fempty_5fleq.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_421
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_421
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_421
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_421
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_421
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_421
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_421
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 he_v17 hinv2 e_v17 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_421
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dz_2deq_2dempty_2dleq s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_421 using hn_v18 hn_v20

theorem case_422_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_422_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_422_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5feq_5fempty_5fleq_5flen.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_422
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_422
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_422
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v23 (by rw [he_v23]; exact empty_args) hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v21 h_v22 dropping h_a3 h_v12 h_v13 h_v16 h_v19 he_v23 hinv2 e_v23 s2 v12 v13 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_422
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 h_v21 dropping h_v15 h_v22 h_v23 hinv3 s3 v15 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v21 h_v25 dropping h_v18 hinv5 s5 v18
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v21 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v21 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 dropping h_a0 h_v21 hinv7 s7 v21
  have hn_v28 := state_proven_nth_ne_stuck_of h_v28 (by good_tac)
  step as ⟨e_v29, he_v29⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v29 (by rw [he_v29]; rfl) h_v28 hinv8 h64 as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 dropping h_v28 he_v29 hinv8 e_v29 s8 v28
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2deq_2dempty_2dleq_2dlen s9 v2 v5 v8 v11 v25 v27 v29 _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 h_v29 as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying dropping h_v11 h_v2 h_v25 h_v27 h_v29 h_v5 h_v8 hinv9 s9 v11 v2 v25 v27 v29 v5 v8
  case_done hinv10 hG with h_v30 in EoCases.__eo_cmd_step_proven.case_422 using hn_v24 hn_v26 hn_v28

theorem case_423_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_423_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_423_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5freplace_5finv.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_423
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_423
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_423
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_423
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_423
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_423
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_423
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dinv s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_423 using hn_v15

theorem case_424_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_424_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_424_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5freplace_5fall_5finv.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_424
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_424
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_424
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_424
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_424
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_424
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_424
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dlen_2dreplace_2dall_2dinv s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_424 using hn_v15

theorem case_425_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_425_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_425_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5fupdate_5finv.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_425
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_425
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_425
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_425
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_425
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 he_v11 hinv2 e_v11 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_425
  store_step with ih.eo__24eo_5fprog_5fstr_2dlen_2dupdate_2dinv s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_425 using

theorem case_426_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_426_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_426_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5foob.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_426
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_426
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_426
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_426
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_426
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_426
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_426
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2doob s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_426 using hn_v15

theorem case_427_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_427_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_427_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5frev.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_427
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_427
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_427
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_427
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_427
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_427
  step as ⟨e_v14, he_v14⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v14 (by rw [he_v14]; exact empty_args) hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 he_v14 hinv2 e_v14 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_427
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2drev s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_427 using hn_v15

theorem case_428_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_428_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_428_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5ffit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_428
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_428
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_428
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_428
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_428
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_428
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_428
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 he_v17 hinv2 e_v17 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_428
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2dfit s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_428 using hn_v18 hn_v20

theorem case_429_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_429_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_429_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5fconcat_5ffit0.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_429
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_429
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_429
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v20 (by rw [he_v20]; exact empty_args) hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 he_v20 hinv2 e_v20 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_429
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2dconcat_2dfit0 s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_429 using hn_v21 hn_v23

theorem case_430_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_430_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_430_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5fconcat_5ffit.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_430
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v19 (by rw [he_v19]; exact empty_args) hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 he_v19 hinv1 e_v19 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_430
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_430
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v26 (by rw [he_v26]; exact empty_args) hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v21 h_v24 h_v25 dropping h_a3 h_v18 h_v19 h_v22 he_v26 hinv2 e_v26 s2 v18 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_430
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v21 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 dropping h_v21 h_v25 h_v26 hinv3 s3 v21 v25 v26
  have hn_v27 := state_proven_nth_ne_stuck_of h_v27 (by good_tac)
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v28 (by rw [he_v28]; rfl) h_v27 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 dropping h_v27 he_v28 hinv4 e_v28 s4 v27
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v24 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v28 dropping h_a0 h_v24 hinv5 s5 v24
  have hn_v29 := state_proven_nth_ne_stuck_of h_v29 (by good_tac)
  step as ⟨e_v30, he_v30⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v30 (by rw [he_v30]; rfl) h_v29 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v28 dropping h_v29 he_v30 hinv6 e_v30 s6 v29
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2dconcat_2dfit s7 v2 v5 v8 v11 v14 v17 v28 v30 _ _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v28 h_v30 as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v28 h_v30 h_v5 h_v8 hinv7 s7 v11 v14 v17 v2 v28 v30 v5 v8
  case_done hinv8 hG with h_v31 in EoCases.__eo_cmd_step_proven.case_430 using hn_v27 hn_v29

theorem case_431_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_431_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_431_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fupdate_5fin_5ffirst_5fconcat.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_431
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v19 (by rw [he_v19]; exact empty_args) hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 he_v19 hinv1 e_v19 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_431
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_431
  step as ⟨e_v32, he_v32⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v32 (by rw [he_v32]; exact empty_args) hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v21 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v18 h_v19 h_v22 h_v25 h_v28 he_v32 hinv2 e_v32 s2 v18 v19 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_431
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v21 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v33, s4, hinv4, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 h_v27 h_v30 dropping h_v21 h_v31 h_v32 hinv3 s3 v21 v31 v32
  have hn_v33 := state_proven_nth_ne_stuck_of h_v33 (by good_tac)
  step as ⟨e_v34, he_v34⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v34 (by rw [he_v34]; rfl) h_v33 hinv4 h64 as ⟨v34, s5, hinv5, h_v34⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 h_v27 h_v30 dropping h_v33 he_v34 hinv4 e_v34 s4 v33
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v24 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v35, s6, hinv6, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v27 h_v30 h_v34 dropping h_v24 hinv5 s5 v24
  have hn_v35 := state_proven_nth_ne_stuck_of h_v35 (by good_tac)
  step as ⟨e_v36, he_v36⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v36 (by rw [he_v36]; rfl) h_v35 hinv6 h64 as ⟨v36, s7, hinv7, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v27 h_v30 h_v34 dropping h_v35 he_v36 hinv6 e_v36 s6 v35
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v27 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v37, s8, hinv8, h_v37⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v30 h_v34 h_v36 dropping h_v27 hinv7 s7 v27
  have hn_v37 := state_proven_nth_ne_stuck_of h_v37 (by good_tac)
  step as ⟨e_v38, he_v38⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v38 (by rw [he_v38]; rfl) h_v37 hinv8 h64 as ⟨v38, s9, hinv9, h_v38⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v30 h_v34 h_v36 dropping h_v37 he_v38 hinv8 e_v38 s8 v37
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v30 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v34 h_v36 h_v38 dropping h_a0 h_v30 hinv9 s9 v30
  have hn_v39 := state_proven_nth_ne_stuck_of h_v39 (by good_tac)
  step as ⟨e_v40, he_v40⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v40 (by rw [he_v40]; rfl) h_v39 hinv10 h64 as ⟨v40, s11, hinv11, h_v40⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v34 h_v36 h_v38 dropping h_v39 he_v40 hinv10 e_v40 s10 v39
  store_step with ih.eo__24eo_5fprog_5fstr_2dupdate_2din_2dfirst_2dconcat s11 v2 v5 v8 v11 v14 v17 v34 v36 v38 v40 _ _ _ _ _ _ _ _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v34 h_v36 h_v38 h_v40 as ⟨v41, s12, hinv12, h_v41⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v34 h_v36 h_v38 h_v40 h_v5 h_v8 hinv11 s11 v11 v14 v17 v2 v34 v36 v38 v40 v5 v8
  case_done hinv12 hG with h_v41 in EoCases.__eo_cmd_step_proven.case_431 using hn_v33 hn_v35 hn_v37 hn_v39

theorem case_432_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_432_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_432_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5fsubstr_5fin_5frange.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_432
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_432
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_432
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v20 (by rw [he_v20]; exact empty_args) hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v18 h_v19 dropping h_a3 h_v10 h_v13 h_v16 h_v9 he_v20 hinv2 e_v20 s2 v10 v13 v16 v9
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_432
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 h_v18 dropping h_v12 h_v19 h_v20 hinv3 s3 v12 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v18 h_v22 dropping h_v15 hinv5 s5 v15
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v18 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v18 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v22 h_v24 dropping h_a0 h_v18 hinv7 s7 v18
  have hn_v25 := state_proven_nth_ne_stuck_of h_v25 (by good_tac)
  step as ⟨e_v26, he_v26⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v26 (by rw [he_v26]; rfl) h_v25 hinv8 h64 as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v22 h_v24 dropping h_v25 he_v26 hinv8 e_v26 s8 v25
  store_step with ih.eo__24eo_5fprog_5fstr_2dlen_2dsubstr_2din_2drange s9 v2 v5 v8 v22 v24 v26 _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v22 h_v24 h_v26 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying dropping h_v2 h_v22 h_v24 h_v26 h_v5 h_v8 hinv9 s9 v2 v22 v24 v26 v5 v8
  case_done hinv10 hG with h_v27 in EoCases.__eo_cmd_step_proven.case_432 using hn_v21 hn_v23 hn_v25

theorem case_433_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_433_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_433_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5fclash.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_433
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_433
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_433
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v20 (by rw [he_v20]; exact empty_args) hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 he_v20 hinv2 e_v20 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_433
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dclash s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_433 using hn_v21 hn_v23

theorem case_434_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_434_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_434_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5fclash_5frev.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_434
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v13 (by rw [he_v13]; exact empty_args) hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 he_v13 hinv1 e_v13 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_434
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_434
  step as ⟨e_v20, he_v20⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v20 (by rw [he_v20]; exact empty_args) hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 he_v20 hinv2 e_v20 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_434
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dclash_2drev s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_434 using hn_v21 hn_v23

theorem case_435_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_435_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_435_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5fclash2.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_435
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_435
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_435
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_435
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_435
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_435
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_435
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 he_v17 hinv2 e_v17 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_435
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dclash2 s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_435 using hn_v18 hn_v20

theorem case_436_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_436_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_436_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5fclash2_5frev.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_436
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_436
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_436
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_436
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v10 (by rw [he_v10]; exact empty_args) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 he_v10 hinv1 e_v10 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_436
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_436
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_436
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 he_v17 hinv2 e_v17 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_436
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dclash2_2drev s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_436 using hn_v18 hn_v20

theorem case_437_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_437_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_437_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_437
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_437
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v15 h_v16 he_v17 hinv2 e_v17 s2 v15 v16
  pat_same a3 v17 with h_a3 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_437
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dunify s3 v2 v5 v8 v11 v14 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v17 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v17 v2 v5 v8
  case_done hinv4 hG with h_v18 in EoCases.__eo_cmd_step_proven.case_437 using

theorem case_438_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_438_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_438_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify_5frev.construct s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping he_v0 e_v0
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_438
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24emb_5fal_2enil.construct s1 e_v16 (by rw [he_v16]; exact empty_args) hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 he_v16 hinv1 e_v16 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_438
  step as ⟨e_v17, he_v17⟩
  store_step with CtorSpec.eo__24emb_5findl_2enil.construct s2 e_v17 (by rw [he_v17]; exact empty_args) hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v15 h_v16 he_v17 hinv2 e_v17 s2 v15 v16
  pat_same a3 v17 with h_a3 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_438
  store_step with ih.eo__24eo_5fprog_5fstr_2dconcat_2dunify_2drev s3 v2 v5 v8 v11 v14 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v17 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v17 v2 v5 v8
  case_done hinv4 hG with h_v18 in EoCases.__eo_cmd_step_proven.case_438 using

end pathos_compiled_checker
