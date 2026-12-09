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

set_option maxHeartbeats 18000000 in
theorem case_0_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_0
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_0
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_is_q s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_q s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_and s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  have h_ite_v56 := (show if_4_eo__24run_5fevaluate s6 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with ih.eo__24run_5fevaluate s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v12 dropping
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_eq s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v13 he_v14 e_v14 v12 v13
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_12 h_v14)
    · ite_branch hbv_12
      store_step with ih.eo__24run_5fevaluate s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_is_z s7 e_v16 (by rw [he_v16]; rfl) h_v15 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_v15 he_v16 e_v16 v15
      store_step with ih.eo__24run_5fevaluate s8 v2 _ hinv8 h64 (hG.rem hrem) h_v2 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v16 dropping hinv8 s8
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_is_z s9 e_v18 (by rw [he_v18]; rfl) h_v17 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v16 dropping h_v17 he_v18 hinv9 e_v18 s9 v17
      step as ⟨e_v19, he_v19⟩
      store_step with Store.builtin_spec_and s10 e_v19 (by rw [he_v19]; rfl) h_v16 h_v18 hinv10 h64 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 dropping h_v16 h_v18 he_v19 hinv10 e_v19 s10 v16 v18
      have h_ite_v55 := (show if_3_eo__24run_5fevaluate s11 v19 v5 v2 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_3_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s11
        rcases Store.boolean_value_term h_v19 with ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩ | ⟨hx_20, hbv_20⟩
        · ite_branch hbv_20
          store_step with ih.eo__24run_5fevaluate s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v19 v19
          store_step with ih.eo__24run_5fevaluate s12 v2 _ hinv12 h64 (hG.rem hrem) h_v2 as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 h_v5 h_v20 dropping
          step as ⟨e_v22, he_v22⟩
          store_step with Store.builtin_spec_eq s13 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv13 h64 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v20 h_v21 he_v22 e_v22 v20 v21
          ite_done hinv14 hG with (eo_ite_true_rep _ hx_20 h_v22)
        · ite_branch hbv_20
          store_step with ih.eo__24run_5fevaluate s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v19 v19
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_is_bin s12 e_v24 (by rw [he_v24]; rfl) h_v23 hinv12 h64 as ⟨v24, s13, hinv13, h_v24⟩ growing hG carrying h_v2 h_v5 dropping h_v23 he_v24 e_v24 v23
          store_step with ih.eo__24run_5fevaluate s13 v2 _ hinv13 h64 (hG.rem hrem) h_v2 as ⟨v25, s14, hinv14, h_v25⟩ growing hG carrying h_v2 h_v5 h_v24 dropping hinv13 s13
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_is_bin s14 e_v26 (by rw [he_v26]; rfl) h_v25 hinv14 h64 as ⟨v26, s15, hinv15, h_v26⟩ growing hG carrying h_v2 h_v5 h_v24 dropping h_v25 he_v26 hinv14 e_v26 s14 v25
          step as ⟨e_v27, he_v27⟩
          store_step with Store.builtin_spec_and s15 e_v27 (by rw [he_v27]; rfl) h_v24 h_v26 hinv15 h64 as ⟨v27, s16, hinv16, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v24 h_v26 he_v27 hinv15 e_v27 s15 v24 v26
          have h_ite_v54 := (show if_2_eo__24run_5fevaluate s16 v27 v5 v2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_2_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s16
            rcases Store.boolean_value_term h_v27 with ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩ | ⟨hx_28, hbv_28⟩
            · ite_branch hbv_28
              store_step with ih.eo__24run_5fevaluate s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v28, s17, hinv17, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
              store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v29, s18, hinv18, h_v29⟩ growing hG carrying h_v2 h_v5 h_v28 dropping
              step as ⟨e_v30, he_v30⟩
              store_step with Store.builtin_spec_eq s18 e_v30 (by rw [he_v30]; rfl) h_v28 h_v29 hinv18 h64 as ⟨v30, s19, hinv19, h_v30⟩ growing hG carrying h_v2 h_v5 dropping h_v28 h_v29 he_v30 e_v30 v28 v29
              ite_done hinv19 hG with (eo_ite_true_rep _ hx_28 h_v30)
            · ite_branch hbv_28
              store_step with ih.eo__24run_5fevaluate s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
              step as ⟨e_v32, he_v32⟩
              store_step with Store.builtin_spec_is_str s17 e_v32 (by rw [he_v32]; rfl) h_v31 hinv17 h64 as ⟨v32, s18, hinv18, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v31 he_v32 e_v32 v31
              store_step with ih.eo__24run_5fevaluate s18 v2 _ hinv18 h64 (hG.rem hrem) h_v2 as ⟨v33, s19, hinv19, h_v33⟩ growing hG carrying h_v2 h_v5 h_v32 dropping hinv18 s18
              step as ⟨e_v34, he_v34⟩
              store_step with Store.builtin_spec_is_str s19 e_v34 (by rw [he_v34]; rfl) h_v33 hinv19 h64 as ⟨v34, s20, hinv20, h_v34⟩ growing hG carrying h_v2 h_v5 h_v32 dropping h_v33 he_v34 hinv19 e_v34 s19 v33
              step as ⟨e_v35, he_v35⟩
              store_step with Store.builtin_spec_and s20 e_v35 (by rw [he_v35]; rfl) h_v32 h_v34 hinv20 h64 as ⟨v35, s21, hinv21, h_v35⟩ growing hG carrying h_v2 h_v5 dropping h_v32 h_v34 he_v35 hinv20 e_v35 s20 v32 v34
              have h_ite_v53 := (show if_1_eo__24run_5fevaluate s21 v35 v5 v2 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_1_eo__24run_5fevaluate
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s21
                rcases Store.boolean_value_term h_v35 with ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩
                · ite_branch hbv_36
                  store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v36, s22, hinv22, h_v36⟩ growing hG carrying h_v2 h_v5 dropping h_v35 v35
                  store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v37, s23, hinv23, h_v37⟩ growing hG carrying h_v2 h_v5 h_v36 dropping
                  step as ⟨e_v38, he_v38⟩
                  store_step with Store.builtin_spec_eq s23 e_v38 (by rw [he_v38]; rfl) h_v36 h_v37 hinv23 h64 as ⟨v38, s24, hinv24, h_v38⟩ growing hG carrying h_v2 h_v5 dropping h_v36 h_v37 he_v38 e_v38 v36 v37
                  ite_done hinv24 hG with (eo_ite_true_rep _ hx_36 h_v38)
                · ite_branch hbv_36
                  store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v39, s22, hinv22, h_v39⟩ growing hG carrying h_v2 h_v5 dropping h_v35 v35
                  step as ⟨e_v40, he_v40⟩
                  store_step with Store.builtin_spec_is_bool s22 e_v40 (by rw [he_v40]; rfl) h_v39 hinv22 h64 as ⟨v40, s23, hinv23, h_v40⟩ growing hG carrying h_v2 h_v5 dropping h_v39 he_v40 e_v40 v39
                  store_step with ih.eo__24run_5fevaluate s23 v2 _ hinv23 h64 (hG.rem hrem) h_v2 as ⟨v41, s24, hinv24, h_v41⟩ growing hG carrying h_v2 h_v5 h_v40 dropping hinv23 s23
                  step as ⟨e_v42, he_v42⟩
                  store_step with Store.builtin_spec_is_bool s24 e_v42 (by rw [he_v42]; rfl) h_v41 hinv24 h64 as ⟨v42, s25, hinv25, h_v42⟩ growing hG carrying h_v2 h_v5 h_v40 dropping h_v41 he_v42 hinv24 e_v42 s24 v41
                  step as ⟨e_v43, he_v43⟩
                  store_step with Store.builtin_spec_and s25 e_v43 (by rw [he_v43]; rfl) h_v40 h_v42 hinv25 h64 as ⟨v43, s26, hinv26, h_v43⟩ growing hG carrying h_v2 h_v5 dropping h_v40 h_v42 he_v43 hinv25 e_v43 s25 v40 v42
                  have h_ite_v52 := (show if_0_eo__24run_5fevaluate s26 v43 v5 v2 ⦃ r s' => s'.Inv ∧ s26.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                    unfold if_0_eo__24run_5fevaluate
                    have hrem := (hG.rem hrem)
                    have hG := Store.Grows.refl s26
                    rcases Store.boolean_value_term h_v43 with ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩
                    · ite_branch hbv_44
                      store_step with ih.eo__24run_5fevaluate s26 v5 _ hinv26 h64 (hG.rem hrem) h_v5 as ⟨v44, s27, hinv27, h_v44⟩ growing hG carrying h_v2 h_v5 dropping h_v43 v43
                      store_step with ih.eo__24run_5fevaluate s27 v2 _ hinv27 h64 (hG.rem hrem) h_v2 as ⟨v45, s28, hinv28, h_v45⟩ growing hG carrying h_v2 h_v5 h_v44 dropping
                      step as ⟨e_v46, he_v46⟩
                      store_step with Store.builtin_spec_eq s28 e_v46 (by rw [he_v46]; rfl) h_v44 h_v45 hinv28 h64 as ⟨v46, s29, hinv29, h_v46⟩ growing hG carrying h_v2 h_v5 dropping h_v44 h_v45 he_v46 e_v46 v44 v45
                      ite_done hinv29 hG with (eo_ite_true_rep _ hx_44 h_v46)
                    · ite_branch hbv_44
                      store_step with CtorSpec.eo__3d.constant s26 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 dropping h_v43 v43
                      store_step with ih.eo__24run_5fevaluate s27 v5 _ hinv27 h64 (hG.rem hrem) h_v5 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v47 dropping h_v5 v5
                      store_step with Store.apply_mk_rep s28 v47 v48 _ _ hinv28 h64 h_v47 h_v48 as ⟨v49, s29, hinv29, h_v49⟩ growing hG carrying h_v2 dropping h_v47 h_v48 hinv28 s28 v47 v48
                      store_step with ih.eo__24run_5fevaluate s29 v2 _ hinv29 h64 (hG.rem hrem) h_v2 as ⟨v50, s30, hinv30, h_v50⟩ growing hG carrying h_v49 dropping h_v2 hinv29 s29 v2
                      store_step with Store.apply_mk_rep s30 v49 v50 _ _ hinv30 h64 h_v49 h_v50 as ⟨v51, s31, hinv31, h_v51⟩ growing hG carrying dropping h_v49 h_v50 hinv30 s30 v49 v50
                      ite_done hinv31 hG with (eo_ite_false_rep _ hx_44 h_v51)
                    · ite_branch hbv_44
                      ite_stuck hinv26 hG with hx_44)
                  store_step with h_ite_v52 as ⟨v52, s27, hinv27, h_v52⟩ growing hG carrying dropping h_ite_v52 h_v2 h_v43 h_v5 hinv26 s26 v2 v43 v5
                  ite_done hinv27 hG with (eo_ite_false_rep _ hx_36 h_v52)
                · ite_branch hbv_36
                  ite_stuck hinv21 hG with hx_36)
              store_step with h_ite_v53 as ⟨v53, s22, hinv22, h_v53⟩ growing hG carrying dropping h_ite_v53 h_v2 h_v35 h_v5 hinv21 s21 v2 v35 v5
              ite_done hinv22 hG with (eo_ite_false_rep _ hx_28 h_v53)
            · ite_branch hbv_28
              ite_stuck hinv16 hG with hx_28)
          store_step with h_ite_v54 as ⟨v54, s17, hinv17, h_v54⟩ growing hG carrying dropping h_ite_v54 h_v2 h_v27 h_v5 hinv16 s16 v2 v27 v5
          ite_done hinv17 hG with (eo_ite_false_rep _ hx_20 h_v54)
        · ite_branch hbv_20
          ite_stuck hinv11 hG with hx_20)
      store_step with h_ite_v55 as ⟨v55, s12, hinv12, h_v55⟩ growing hG carrying dropping h_ite_v55 h_v19 h_v2 h_v5 hinv11 s11 v19 v2 v5
      ite_done hinv12 hG with (eo_ite_false_rep _ hx_12 h_v55)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v56 as ⟨v56, s7, hinv7, h_v56⟩ growing hG carrying dropping h_ite_v56 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v56 in EoCases.__run_evaluate.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 0 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_0_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_0
  · simp only [ite_true]
    exact case_0_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_1_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_1
  store_step with CtorSpec.eo_not.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_1
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_not s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_1 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 1 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_1_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_not as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.not) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_1
  · simp only [ite_true]
    exact case_1_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_2_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_2
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_2
  store_step with CtorSpec.eo_ite.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_2
  store_step with ih.eo__24run_5fevaluate s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  have h_ite_v13 := (show if_5_eo__24run_5fevaluate s2 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v5 v10 v5
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_11 h_v11)
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v12, s3, hinv3, h_v12⟩ growing hG carrying dropping h_v10 h_v2 h_v5 v10 v2 v5
      ite_done hinv3 hG with (eo_ite_false_rep _ hx_11 h_v12)
    · ite_branch hbv_11
      ite_stuck hinv2 hG with hx_11)
  store_step with h_ite_v13 as ⟨v13, s3, hinv3, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v10 h_v2 h_v5 hinv2 s2 v10 v2 v5
  case_done hinv3 hG with h_v13 in EoCases.__run_evaluate.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 2 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_2_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_ite as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ite) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_2
  · simp only [ite_true]
    exact case_2_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_3_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_3
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_3
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_or s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 3 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_3_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_or as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_3
  · simp only [ite_true]
    exact case_3_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_4_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_4
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_4
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_not s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_or s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__run_evaluate.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 4 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_4_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d_3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.imp) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_4
  · simp only [ite_true]
    exact case_4_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_5_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_5
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_5
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_and s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 5 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_5_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_5_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_and as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_5
  · simp only [ite_true]
    exact case_5_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_6_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_6
  store_step with CtorSpec.eo_xor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_6
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_xor s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 6 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_6_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_6_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_xor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.xor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_6
  · simp only [ite_true]
    exact case_6_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_7_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_7
  store_step with CtorSpec.eo__3c.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_7
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_neg s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_7 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 7 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_7_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_7_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_7_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.lt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_7
  · simp only [ite_true]
    exact case_7_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_8_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_8_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_8
  store_step with CtorSpec.eo__3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_8
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_neg s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  store_step with ih.eo__24run_5fevaluate s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v11 dropping h_v5 hinv6 s6 v5
  store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v2 hinv7 s7 v2
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_neg s8 e_v14 (by rw [he_v14]; rfl) h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v11 h_v12 dropping h_v13 he_v14 hinv8 e_v14 s8 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_add s9 e_v15 (by rw [he_v15]; rfl) h_v12 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 dropping h_v12 h_v14 he_v15 hinv9 e_v15 s9 v12 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_to_q s10 e_v16 (by rw [he_v16]; rfl) h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v11 dropping h_v15 he_v16 hinv10 e_v16 s10 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s11 _ hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_v11 h_v16 dropping hinv11 s11
  replace h_v18 := Represents.rep_of_eq h_v18 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_eq s12 e_v19 (by rw [he_v19]; rfl) h_v16 h_v18 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_v11 dropping h_v16 h_v18 he_v19 hinv12 e_v19 s12 v16 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_or s13 e_v20 (by rw [he_v20]; rfl) h_v11 h_v19 hinv13 h64 as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying dropping h_v11 h_v19 he_v20 hinv13 e_v20 s13 v11 v19
  case_done hinv14 hG with h_v20 in EoCases.__run_evaluate.case_8 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 8 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_8_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_8_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_8_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_8
  · simp only [ite_true]
    exact case_8_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_9_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_9_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_9
  store_step with CtorSpec.eo__3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_9
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v5 hinv2 s2 v5
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_neg s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_9 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 9 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_9_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_9_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_9_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.gt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_9
  · simp only [ite_true]
    exact case_9_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_10_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_10_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_10
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_10
  store_step with CtorSpec.eo__3e_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_10
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_neg s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v5 h_v11 dropping h_v2 hinv6 s6 v2
  store_step with ih.eo__24run_5fevaluate s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v5 hinv7 s7 v5
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_neg s8 e_v14 (by rw [he_v14]; rfl) h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v11 h_v12 dropping h_v13 he_v14 hinv8 e_v14 s8 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_add s9 e_v15 (by rw [he_v15]; rfl) h_v12 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v11 dropping h_v12 h_v14 he_v15 hinv9 e_v15 s9 v12 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_to_q s10 e_v16 (by rw [he_v16]; rfl) h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v11 dropping h_v15 he_v16 hinv10 e_v16 s10 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s11 _ hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_v11 h_v16 dropping hinv11 s11
  replace h_v18 := Represents.rep_of_eq h_v18 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_eq s12 e_v19 (by rw [he_v19]; rfl) h_v16 h_v18 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_v11 dropping h_v16 h_v18 he_v19 hinv12 e_v19 s12 v16 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_or s13 e_v20 (by rw [he_v20]; rfl) h_v11 h_v19 hinv13 h64 as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying dropping h_v11 h_v19 he_v20 hinv13 e_v20 s13 v11 v19
  case_done hinv14 hG with h_v20 in EoCases.__run_evaluate.case_10 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 10 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_10_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_10_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_10_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.geq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_10
  · simp only [ite_true]
    exact case_10_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_11_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_11_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_11
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_11
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_11
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_11 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 11 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_11_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_11_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_11 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_11 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_11_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.plus) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_11
  · simp only [ite_true]
    exact case_11_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_12_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_12_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_12
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_12
  store_step with CtorSpec.eo__2d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_12
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  case_done hinv5 hG with h_v10 in EoCases.__run_evaluate.case_12 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 12 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_12_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_12_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_12 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_12 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_12_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_12
  · simp only [ite_true]
    exact case_12_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_13_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_13_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_13
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_13
  store_step with CtorSpec.eo__2a.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_13
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_mul s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_13 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 13 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_13_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_13_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_13 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_13 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_13_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mult) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_13
  · simp only [ite_true]
    exact case_13_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_14_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_14_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_14
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_14
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_neg s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_14 using hn_a0 hn_v1 hn_v2

set_option linter.internalConstructors false in
set_option maxHeartbeats 18000000 in
/-- Case 14 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_14_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_14_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_14 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_14 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_14_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__24eoo_5f_2d_2e2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.__eoo_neg_2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_14
  · simp only [ite_true]
    exact case_14_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_15_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_15_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_15
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_15
  store_step with CtorSpec.eo__2f.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_15
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_q s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_q s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_rat_div s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_15 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 15 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_15_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_15_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_15 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_15_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_15
  · simp only [ite_true]
    exact case_15_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_16_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_16_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_16 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_16 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_16_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_16
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_16
  store_step with CtorSpec.eo__2f_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_16
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_q s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s3 _ hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  replace h_v10 := Represents.rep_of_eq h_v10 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_eq s4 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv4 e_v11 s4 v10 v8
  have h_ite_v19 := (show if_8_eo__24run_5fevaluate s5 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_8_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s5 _ hinv5 h64 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      replace h_v13 := Represents.rep_of_eq h_v13 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_12 h_v13)
    · ite_branch hbv_12
      store_step with ih.eo__24run_5fevaluate s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 dropping h_v11 h_v5 v11 v5
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_to_q s6 e_v15 (by rw [he_v15]; rfl) h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 dropping h_v14 he_v15 e_v15 v14
      store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v15 dropping h_v2 hinv7 s7 v2
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_to_q s8 e_v17 (by rw [he_v17]; rfl) h_v16 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v15 dropping h_v16 he_v17 hinv8 e_v17 s8 v16
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_rat_div s9 e_v18 (by rw [he_v18]; rfl) h_v15 h_v17 hinv9 h64 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying dropping h_v15 h_v17 he_v18 hinv9 e_v18 s9 v15 v17
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_12 h_v18)
    · ite_branch hbv_12
      ite_stuck hinv5 hG with hx_12)
  store_step with h_ite_v19 as ⟨v19, s6, hinv6, h_v19⟩ growing hG carrying dropping h_ite_v19 h_v11 h_v2 h_v5 hinv5 s5 v11 v2 v5
  case_done hinv6 hG with h_v19 in EoCases.__run_evaluate.case_16 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 16 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_16_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_16_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_16 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_16 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_16_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_16
  · simp only [ite_true]
    exact case_16_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_17_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_17_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_17 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_17 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_17_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_17
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_17
  store_step with CtorSpec.eo_div.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_17
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_int_div s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_17 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 17 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_17_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_17_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_17 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_17 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_17_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_div as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.div) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_17
  · simp only [ite_true]
    exact case_17_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_18_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_18_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_18 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_18 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_18_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_18
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_18
  store_step with CtorSpec.eo_div_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_18
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  have h_ite_v14 := (show if_9_eo__24run_5fevaluate s4 v9 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_9_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v9 v9
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_10 h_v10)
    · ite_branch hbv_10
      store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v5 h_v9 v5 v9
      store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v11 dropping h_v2 v2
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_int_div s6 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying dropping h_v11 h_v12 he_v13 hinv6 e_v13 s6 v11 v12
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_10 h_v13)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v14 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_ite_v14 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v14 in EoCases.__run_evaluate.case_18 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 18 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_18_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_18_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_18 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_18 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_18_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_div_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.div_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_18
  · simp only [ite_true]
    exact case_18_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_19_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_19_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_19 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_19_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_19
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_19
  store_step with CtorSpec.eo_mod.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_19
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_int_mod s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_19 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 19 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_19_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_19_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_19 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_19 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_19_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_mod as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mod) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_19
  · simp only [ite_true]
    exact case_19_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_20_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_20_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_20 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_20 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_20_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_20
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_20
  store_step with CtorSpec.eo_mod_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_20
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_eq s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  have h_ite_v14 := (show if_10_eo__24run_5fevaluate s4 v9 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_10_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v9 v9
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_10 h_v10)
    · ite_branch hbv_10
      store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v5 h_v9 v5 v9
      store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v11 dropping h_v2 v2
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_int_mod s6 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying dropping h_v11 h_v12 he_v13 hinv6 e_v13 s6 v11 v12
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_10 h_v13)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v14 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_ite_v14 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v14 in EoCases.__run_evaluate.case_20 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 20 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_20_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_20_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_20 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_20 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_20_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_mod_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mod_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_20
  · simp only [ite_true]
    exact case_20_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_21_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_21_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_21 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_21 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_21_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_21
  store_step with CtorSpec.eo_to_5freal.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_21
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_q s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_21 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 21 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_21_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_21_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_21 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_21 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_21_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5freal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_real) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_21
  · simp only [ite_true]
    exact case_21_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_22_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_22_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_22 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_22 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_22_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_22
  store_step with CtorSpec.eo_to_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_22
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_22 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 22 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_22_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_22_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_22 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_22 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_22_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_22
  · simp only [ite_true]
    exact case_22_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_23_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_23_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_23 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_23_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_23
  store_step with CtorSpec.eo_is_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_23
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_to_q s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping h_v2 hinv4 s4 v2
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_q s5 e_v8 (by rw [he_v8]; rfl) h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v6 dropping h_v7 he_v8 hinv5 e_v8 s5 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_eq s6 e_v9 (by rw [he_v9]; rfl) h_v6 h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v6 h_v8 he_v9 hinv6 e_v9 s6 v6 v8
  case_done hinv7 hG with h_v9 in EoCases.__run_evaluate.case_23 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 23 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_23_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_23_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_23 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_23_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_is_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.is_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_23
  · simp only [ite_true]
    exact case_23_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_24_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_24_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_24 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_24 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_24_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_24
  store_step with CtorSpec.eo_abs.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_24
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_neg s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v9 := (show if_11_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_11_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_neg s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_6 h_v7)
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_v2 h_v5 v2 v5
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_6 h_v8)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v9 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_ite_v9 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_24 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 24 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_24_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_24_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_24 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_24 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_24_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_abs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.abs) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_24
  · simp only [ite_true]
    exact case_24_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_25_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_25_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_25 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_25 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_25_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_25
  store_step with CtorSpec.eo_int_2elog2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_25
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v16 := (show if_13_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_13_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_is_neg s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      have h_ite_v12 := (show if_12_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_12_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_8 h_v8)
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s5 2#u32 (2) (by rfl) hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v2 dropping h_v7 v7
          store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 h_v9 dropping
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_log s7 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v9 he_v11 hinv7 e_v11 s7 v10 v9
          ite_done hinv8 hG with (eo_ite_false_rep _ hx_8 h_v11)
        · ite_branch hbv_8
          ite_stuck hinv5 hG with hx_8)
      store_step with h_ite_v12 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 dropping h_ite_v12 h_v7 v7
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_6 h_v12)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_int_2elog2.constant s3 hinv3 h64 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v13 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v13 v14 _ _ hinv5 h64 h_v13 h_v14 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv5 s5 v13 v14
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v15)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v16 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying dropping h_ite_v16 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v16 in EoCases.__run_evaluate.case_25 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 25 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_25_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_25_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_25 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_25 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_25_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2elog2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_log2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_25
  · simp only [ite_true]
    exact case_25_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_26_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_26_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_26 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_26_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_26
  store_step with CtorSpec.eo_int_2epow2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_26
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v16 := (show if_15_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_15_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_is_neg s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      have h_ite_v12 := (show if_14_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_14_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s5 0#u32 (0) (by rfl) hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_8 h_v8)
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s5 2#u32 (2) (by rfl) hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v2 dropping h_v7 v7
          store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 h_v9 dropping
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_pow s7 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v9 he_v11 hinv7 e_v11 s7 v10 v9
          ite_done hinv8 hG with (eo_ite_false_rep _ hx_8 h_v11)
        · ite_branch hbv_8
          ite_stuck hinv5 hG with hx_8)
      store_step with h_ite_v12 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 dropping h_ite_v12 h_v7 v7
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_6 h_v12)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_int_2epow2.constant s3 hinv3 h64 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v13 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v13 v14 _ _ hinv5 h64 h_v13 h_v14 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_v13 h_v14 hinv5 s5 v13 v14
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v15)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v16 as ⟨v16, s4, hinv4, h_v16⟩ growing hG carrying dropping h_ite_v16 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v16 in EoCases.__run_evaluate.case_26 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 26 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_26_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_26_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_26 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_26 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_26_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2epow2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_pow2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_26
  · simp only [ite_true]
    exact case_26_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_27_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_27_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_27 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_27 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_27_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_27
  store_step with CtorSpec.eo_int_2eispow2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_27
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v30 := (show if_19_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_19_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_is_neg s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      have h_ite_v26 := (show if_18_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_18_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
        · ite_branch hbv_8
          store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_8 h_v8)
        · ite_branch hbv_8
          store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v2 dropping h_v7 v7
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 2#u32 (2) (by rfl) hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 h_v9 dropping
          store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 h_v9 h_v10 dropping hinv7 s7
          step as ⟨e_v12, he_v12⟩
          store_step with Store.builtin_spec_is_z s8 e_v12 (by rw [he_v12]; rfl) h_v11 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v11 he_v12 hinv8 e_v12 s8 v11
          have h_ite_v23 := (show if_17_eo__24run_5fevaluate s9 v12 v2 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_17_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s9
            rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
            · ite_branch hbv_13
              store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v12 v12
              step as ⟨e_v14, he_v14⟩
              store_step with Store.builtin_spec_is_neg s10 e_v14 (by rw [he_v14]; rfl) h_v13 hinv10 h64 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v13 he_v14 e_v14 v13
              have h_ite_v19 := (show if_16_eo__24run_5fevaluate s11 v14 v2 ⦃ r s' => s'.Inv ∧ s11.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_16_eo__24run_5fevaluate
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s11
                rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
                · ite_branch hbv_15
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s11 0#u32 (0) (by rfl) hinv11 h64 as ⟨v15, s12, hinv12, h_v15⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v14 v14
                  ite_done hinv12 hG with (eo_ite_true_rep _ hx_15 h_v15)
                · ite_branch hbv_15
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s11 2#u32 (2) (by rfl) hinv11 h64 as ⟨v16, s12, hinv12, h_v16⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v14 v14
                  store_step with ih.eo__24run_5fevaluate s12 v2 _ hinv12 h64 (hG.rem hrem) h_v2 as ⟨v17, s13, hinv13, h_v17⟩ growing hG carrying h_v2 h_v9 h_v10 h_v16 dropping
                  step as ⟨e_v18, he_v18⟩
                  store_step with Store.builtin_spec_log s13 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv13 h64 as ⟨v18, s14, hinv14, h_v18⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v16 h_v17 he_v18 hinv13 e_v18 s13 v16 v17
                  ite_done hinv14 hG with (eo_ite_false_rep _ hx_15 h_v18)
                · ite_branch hbv_15
                  ite_stuck hinv11 hG with hx_15)
              store_step with h_ite_v19 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_ite_v19 h_v14 v14
              ite_done hinv12 hG with (eo_ite_true_rep _ hx_13 h_v19)
            · ite_branch hbv_13
              store_step with CtorSpec.eo_int_2elog2.constant s9 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v12 v12
              store_step with ih.eo__24run_5fevaluate s10 v2 _ hinv10 h64 (hG.rem hrem) h_v2 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_v2 h_v9 h_v10 h_v20 dropping
              store_step with Store.apply_mk_rep s11 v20 v21 _ _ hinv11 h64 h_v20 h_v21 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v20 h_v21 v20 v21
              ite_done hinv12 hG with (eo_ite_false_rep _ hx_13 h_v22)
            · ite_branch hbv_13
              ite_stuck hinv9 hG with hx_13)
          store_step with h_ite_v23 as ⟨v23, s10, hinv10, h_v23⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_ite_v23 h_v12 hinv9 s9 v12
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_pow s10 e_v24 (by rw [he_v24]; rfl) h_v10 h_v23 hinv10 h64 as ⟨v24, s11, hinv11, h_v24⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v23 he_v24 hinv10 e_v24 s10 v10 v23
          step as ⟨e_v25, he_v25⟩
          store_step with Store.builtin_spec_eq s11 e_v25 (by rw [he_v25]; rfl) h_v9 h_v24 hinv11 h64 as ⟨v25, s12, hinv12, h_v25⟩ growing hG carrying h_v2 dropping h_v24 h_v9 he_v25 hinv11 e_v25 s11 v24 v9
          ite_done hinv12 hG with (eo_ite_false_rep _ hx_8 h_v25)
        · ite_branch hbv_8
          ite_stuck hinv5 hG with hx_8)
      store_step with h_ite_v26 as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 dropping h_ite_v26 h_v7 v7
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_6 h_v26)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_int_2eispow2.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_v27 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v27 v28 _ _ hinv5 h64 h_v27 h_v28 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying dropping h_v27 h_v28 hinv5 s5 v27 v28
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v29)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v30 as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying dropping h_ite_v30 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v30 in EoCases.__run_evaluate.case_27 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 27 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_27_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_27_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_27 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_27 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_27_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_int_2eispow2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.int_ispow2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_27
  · simp only [ite_true]
    exact case_27_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_28_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_28_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_28 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_28 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_28_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_28
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_28
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_28
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_concat s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_28 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 28 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_28_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_28_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_28 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_28 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_28_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_28
  · simp only [ite_true]
    exact case_28_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_29_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_29_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_29 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_29 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_29_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_29
  store_step with CtorSpec.eo_str_2elen.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_29
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_len s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_29 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 29 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_29_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_29_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_29 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_29 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_29_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2elen as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_len) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_29
  · simp only [ite_true]
    exact case_29_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_30_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_30_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_30 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_30 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_30_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_30
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_30
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_30
  store_step with CtorSpec.eo_str_2esubstr.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_30
  store_step with ih.eo__24run_5fevaluate s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v10 dropping hinv2 s2
  store_step with ih.eo__24run_5fevaluate s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v10 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v10 h_v11 h_v12 dropping h_v2 hinv4 s4 v2
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_add s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v10 h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by rfl) hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v10 h_v11 h_v14 dropping hinv6 s6
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_add s7 e_v16 (by rw [he_v16]; rfl) h_v14 h_v15 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v10 h_v11 dropping h_v14 h_v15 he_v16 hinv7 e_v16 s7 v14 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_extract s8 e_v17 (by rw [he_v17]; rfl) h_v10 h_v11 h_v16 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying dropping h_v10 h_v11 h_v16 he_v17 hinv8 e_v17 s8 v10 v11 v16
  case_done hinv9 hG with h_v17 in EoCases.__run_evaluate.case_30 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 30 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_30_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_30_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_30 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_30 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_30_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2esubstr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_substr) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_30
  · simp only [ite_true]
    exact case_30_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_31_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_31_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_31 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_31_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_31
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_31
  store_step with CtorSpec.eo_str_2eat.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_31
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping hinv2 s2
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_extract s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v8 h_v9 he_v10 hinv4 e_v10 s4 v7 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__run_evaluate.case_31 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 31 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_31_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_31_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_31 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_31_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2eat as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_at) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_31
  · simp only [ite_true]
    exact case_31_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_32_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_32_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_32 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_32 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_32_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_32
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_32
  store_step with CtorSpec.eo_str_2econtains.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_32
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_find s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_neg s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_not s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_32 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 32 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_32_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_32_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_32 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_32 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_32_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2econtains as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_contains) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_32
  · simp only [ite_true]
    exact case_32_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_33_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_33_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_33 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_33 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_33_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_33
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_33
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_33
  store_step with CtorSpec.eo_str_2ereplace.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_33
  store_step with ih.eo__24run_5fevaluate s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_to_str s2 e_v11 (by rw [he_v11]; rfl) h_v10 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 he_v11 hinv2 e_v11 s2 v10
  store_step with ih.eo__24run_5fevaluate s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping hinv3 s3
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_to_str s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_find s5 e_v14 (by rw [he_v14]; rfl) h_v11 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v11 h_v13 he_v14 hinv5 e_v14 s5 v11 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s6 e_v15 (by rw [he_v15]; rfl) h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 he_v15 hinv6 e_v15 s6 v14
  have h_ite_v42 := (show if_23_eo__24run_5fevaluate s7 v15 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_23_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s7
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      store_step with ih.eo__24run_5fevaluate s7 v8 _ hinv7 h64 (hG.rem hrem) h_v8 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 v15
      ite_done hinv8 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      store_step with ih.eo__24run_5fevaluate s7 v8 _ hinv7 h64 (hG.rem hrem) h_v8 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 v15
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 dropping
      store_step with ih.eo__24run_5fevaluate s9 v8 _ hinv9 h64 (hG.rem hrem) h_v8 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 dropping hinv9 s9
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_to_str s10 e_v20 (by rw [he_v20]; rfl) h_v19 hinv10 h64 as ⟨v20, s11, hinv11, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 dropping h_v19 he_v20 hinv10 e_v20 s10 v19
      store_step with ih.eo__24run_5fevaluate s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v21, s12, hinv12, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 h_v20 dropping hinv11 s11
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_to_str s12 e_v22 (by rw [he_v22]; rfl) h_v21 hinv12 h64 as ⟨v22, s13, hinv13, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 h_v20 dropping h_v21 he_v22 hinv12 e_v22 s12 v21
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_find s13 e_v23 (by rw [he_v23]; rfl) h_v20 h_v22 hinv13 h64 as ⟨v23, s14, hinv14, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 dropping h_v20 h_v22 he_v23 hinv13 e_v23 s13 v20 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s14 1#u32 (-1) (by rfl) hinv14 h64 as ⟨v24, s15, hinv15, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 h_v23 dropping hinv14 s14
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_add s15 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv15 h64 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v17 h_v18 dropping h_v23 h_v24 he_v25 hinv15 e_v25 s15 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_extract s16 e_v26 (by rw [he_v26]; rfl) h_v17 h_v18 h_v25 hinv16 h64 as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v17 h_v18 h_v25 he_v26 hinv16 e_v26 s16 v17 v18 v25
      store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v27, s18, hinv18, h_v27⟩ growing hG carrying h_v5 h_v8 h_v26 dropping h_v2 hinv17 s17 v2
      step as ⟨e_v28, he_v28⟩
      store_step with Store.builtin_spec_concat s18 e_v28 (by rw [he_v28]; rfl) h_v26 h_v27 hinv18 h64 as ⟨v28, s19, hinv19, h_v28⟩ growing hG carrying h_v5 h_v8 dropping h_v26 h_v27 he_v28 hinv18 e_v28 s18 v26 v27
      store_step with ih.eo__24run_5fevaluate s19 v8 _ hinv19 h64 (hG.rem hrem) h_v8 as ⟨v29, s20, hinv20, h_v29⟩ growing hG carrying h_v5 h_v8 h_v28 dropping hinv19 s19
      store_step with ih.eo__24run_5fevaluate s20 v8 _ hinv20 h64 (hG.rem hrem) h_v8 as ⟨v30, s21, hinv21, h_v30⟩ growing hG carrying h_v5 h_v8 h_v28 h_v29 dropping hinv20 s20
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_to_str s21 e_v31 (by rw [he_v31]; rfl) h_v30 hinv21 h64 as ⟨v31, s22, hinv22, h_v31⟩ growing hG carrying h_v5 h_v8 h_v28 h_v29 dropping h_v30 he_v31 hinv21 e_v31 s21 v30
      store_step with ih.eo__24run_5fevaluate s22 v5 _ hinv22 h64 (hG.rem hrem) h_v5 as ⟨v32, s23, hinv23, h_v32⟩ growing hG carrying h_v5 h_v8 h_v28 h_v29 h_v31 dropping hinv22 s22
      step as ⟨e_v33, he_v33⟩
      store_step with Store.builtin_spec_to_str s23 e_v33 (by rw [he_v33]; rfl) h_v32 hinv23 h64 as ⟨v33, s24, hinv24, h_v33⟩ growing hG carrying h_v5 h_v8 h_v28 h_v29 h_v31 dropping h_v32 he_v33 hinv23 e_v33 s23 v32
      step as ⟨e_v34, he_v34⟩
      store_step with Store.builtin_spec_find s24 e_v34 (by rw [he_v34]; rfl) h_v31 h_v33 hinv24 h64 as ⟨v34, s25, hinv25, h_v34⟩ growing hG carrying h_v5 h_v8 h_v28 h_v29 dropping h_v31 h_v33 he_v34 hinv24 e_v34 s24 v31 v33
      store_step with ih.eo__24run_5fevaluate s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v35, s26, hinv26, h_v35⟩ growing hG carrying h_v8 h_v28 h_v29 h_v34 dropping h_v5 hinv25 s25 v5
      step as ⟨e_v36, he_v36⟩
      store_step with Store.builtin_spec_len s26 e_v36 (by rw [he_v36]; rfl) h_v35 hinv26 h64 as ⟨v36, s27, hinv27, h_v36⟩ growing hG carrying h_v8 h_v28 h_v29 h_v34 dropping h_v35 he_v36 hinv26 e_v36 s26 v35
      step as ⟨e_v37, he_v37⟩
      store_step with Store.builtin_spec_add s27 e_v37 (by rw [he_v37]; rfl) h_v34 h_v36 hinv27 h64 as ⟨v37, s28, hinv28, h_v37⟩ growing hG carrying h_v8 h_v28 h_v29 dropping h_v34 h_v36 he_v37 hinv27 e_v37 s27 v34 v36
      store_step with ih.eo__24run_5fevaluate s28 v8 _ hinv28 h64 (hG.rem hrem) h_v8 as ⟨v38, s29, hinv29, h_v38⟩ growing hG carrying h_v28 h_v29 h_v37 dropping h_v8 hinv28 s28 v8
      step as ⟨e_v39, he_v39⟩
      store_step with Store.builtin_spec_len s29 e_v39 (by rw [he_v39]; rfl) h_v38 hinv29 h64 as ⟨v39, s30, hinv30, h_v39⟩ growing hG carrying h_v28 h_v29 h_v37 dropping h_v38 he_v39 hinv29 e_v39 s29 v38
      step as ⟨e_v40, he_v40⟩
      store_step with Store.builtin_spec_extract s30 e_v40 (by rw [he_v40]; rfl) h_v29 h_v37 h_v39 hinv30 h64 as ⟨v40, s31, hinv31, h_v40⟩ growing hG carrying h_v28 dropping h_v29 h_v37 h_v39 he_v40 hinv30 e_v40 s30 v29 v37 v39
      step as ⟨e_v41, he_v41⟩
      store_step with Store.builtin_spec_concat s31 e_v41 (by rw [he_v41]; rfl) h_v28 h_v40 hinv31 h64 as ⟨v41, s32, hinv32, h_v41⟩ growing hG carrying dropping h_v28 h_v40 he_v41 hinv31 e_v41 s31 v28 v40
      ite_done hinv32 hG with (eo_ite_false_rep _ hx_16 h_v41)
    · ite_branch hbv_16
      ite_stuck hinv7 hG with hx_16)
  store_step with h_ite_v42 as ⟨v42, s8, hinv8, h_v42⟩ growing hG carrying dropping h_ite_v42 h_v15 h_v2 h_v5 h_v8 hinv7 s7 v15 v2 v5 v8
  case_done hinv8 hG with h_v42 in EoCases.__run_evaluate.case_33 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 33 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_33_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_33_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_33 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_33 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_33_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_33
  · simp only [ite_true]
    exact case_33_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_34_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_34_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_34 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_34 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_34_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_34
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_34
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_34
  store_step with CtorSpec.eo_str_2ereplace_5fall.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_34
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_str s1 e_v10 (by rw [he_v10]; rfl) h_v8 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 he_v10 hinv1 e_v10 s1 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_str s2 e_v11 (by rw [he_v11]; rfl) h_v5 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping he_v11 hinv2 e_v11 s2
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_and s3 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 he_v12 hinv3 e_v12 s3 v10 v11
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_is_str s4 e_v13 (by rw [he_v13]; rfl) h_v2 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping he_v13 hinv4 e_v13 s4
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  have h_ite_v31 := (show if_25_eo__24run_5fevaluate s6 v14 v5 v8 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_25_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
    · ite_branch hbv_15
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s6 _ _ rfl hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_eq s7 e_v16 (by rw [he_v16]; rfl) h_v5 h_v15 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 e_v16 v15
      have h_ite_v26 := (show if_24_eo__24run_5fevaluate s8 v16 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_24_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_term h_v16 with ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩
        · ite_branch hbv_17
          ite_done hinv8 hG with (eo_ite_true_rep _ hx_17 h_v8)
        · ite_branch hbv_17
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s8 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v16 v16
          step as ⟨e_v18, he_v18⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v18 (by rw [he_v18]; rfl) h_v17 h_v8 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v17 he_v18 e_v18 v17
          store_step with ih.eo__24str_5fflatten s10 v18 _ hinv10 h64 (hG.rem hrem) h_v18 as ⟨v19, s11, hinv11, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v18 v18
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v20, s12, hinv12, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping hinv11 s11
          step as ⟨e_v21, he_v21⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s12 e_v21 (by rw [he_v21]; rfl) h_v20 h_v5 hinv12 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v21, s13, hinv13, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv12 e_v21 s12 v20
          store_step with ih.eo__24str_5fflatten s13 v21 _ hinv13 h64 (hG.rem hrem) h_v21 as ⟨v22, s14, hinv14, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v21 hinv13 s13 v21
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s14 0#u32 (0) (by rfl) hinv14 h64 as ⟨v23, s15, hinv15, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 h_v22 dropping hinv14 s14
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_len s15 e_v24 (by rw [he_v24]; rfl) h_v5 hinv15 h64 as ⟨v24, s16, hinv16, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 h_v22 h_v23 dropping he_v24 hinv15 e_v24 s15
          store_step with ih.eo__24str_5feval_5freplace_5fall_5frec s16 v19 v22 v2 v23 v24 _ _ _ _ _ hinv16 h64 (hG.rem hrem) h_v19 h_v22 h_v2 h_v23 h_v24 as ⟨v25, s17, hinv17, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v19 h_v22 h_v23 h_v24 hinv16 s16 v19 v22 v23 v24
          ite_done hinv17 hG with (eo_ite_false_rep _ hx_17 h_v25)
        · ite_branch hbv_17
          ite_stuck hinv8 hG with hx_17)
      store_step with h_ite_v26 as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_ite_v26 h_v16 v16
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_15 h_v26)
    · ite_branch hbv_15
      store_step with CtorSpec.eo_str_2ereplace_5fall.constant s6 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 v14
      store_step with Store.apply_rep s7 v27 v8 _ _ hinv7 h64 h_v27 h_v8 (by ns_tac) (by ns_tac) as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 h_v8 v27 v8
      store_step with Store.apply_rep s8 v28 v5 _ _ hinv8 h64 h_v28 h_v5 (by ns_tac) (by ns_tac) as ⟨v29, s9, hinv9, h_v29⟩ growing hG carrying h_v2 dropping h_v28 h_v5 hinv8 s8 v28 v5
      store_step with Store.apply_rep s9 v29 v2 _ _ hinv9 h64 h_v29 h_v2 (by ns_tac) (by ns_tac) as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying dropping h_v2 h_v29 hinv9 s9 v2 v29
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_15 h_v30)
    · ite_branch hbv_15
      ite_stuck hinv6 hG with hx_15)
  store_step with h_ite_v31 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying dropping h_ite_v31 h_v14 h_v2 h_v5 h_v8 hinv6 s6 v14 v2 v5 v8
  case_done hinv7 hG with h_v31 in EoCases.__run_evaluate.case_34 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 34 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_34_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_34_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_34 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_34 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_34_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace_5fall as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace_all) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_34
  · simp only [ite_true]
    exact case_34_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_35_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_35_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_35 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_35 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_35_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_35
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_35
  store_step with CtorSpec.eo_str_2eprefixof.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_35
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 h_v7 dropping h_v2 hinv2 s2 v2
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v7 h_v8 h_v9 dropping h_v5 hinv4 s4 v5
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_len s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v7 h_v8 h_v9 dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by rfl) hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v7 h_v8 h_v9 h_v11 dropping hinv6 s6
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_add s7 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v7 h_v8 h_v9 dropping h_v11 h_v12 he_v13 hinv7 e_v13 s7 v11 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_extract s8 e_v14 (by rw [he_v14]; rfl) h_v8 h_v9 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v7 dropping h_v13 h_v8 h_v9 he_v14 hinv8 e_v14 s8 v13 v8 v9
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_eq s9 e_v15 (by rw [he_v15]; rfl) h_v7 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying dropping h_v14 h_v7 he_v15 hinv9 e_v15 s9 v14 v7
  case_done hinv10 hG with h_v15 in EoCases.__run_evaluate.case_35 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 35 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_35_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_35_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_35 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_35 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_35_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2eprefixof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_prefixof) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_35
  · simp only [ite_true]
    exact case_35_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_36_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_36_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_36 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_36 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_36_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_36
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_36
  store_step with CtorSpec.eo_str_2esuffixof.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_36
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_len s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24run_5fevaluate s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v7 h_v8 h_v10 dropping h_v5 hinv5 s5 v5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_len s6 e_v12 (by rw [he_v12]; rfl) h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v7 h_v8 h_v10 dropping h_v11 he_v12 hinv6 e_v12 s6 v11
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_neg s7 e_v13 (by rw [he_v13]; rfl) h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v7 h_v8 h_v10 dropping h_v12 he_v13 hinv7 e_v13 s7 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_add s8 e_v14 (by rw [he_v14]; rfl) h_v10 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v7 h_v8 dropping h_v10 h_v13 he_v14 hinv8 e_v14 s8 v10 v13
  store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v7 h_v8 h_v14 dropping h_v2 hinv9 s9 v2
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_len s10 e_v16 (by rw [he_v16]; rfl) h_v15 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v7 h_v8 h_v14 dropping h_v15 he_v16 hinv10 e_v16 s10 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s11 1#u32 (-1) (by rfl) hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v7 h_v8 h_v14 h_v16 dropping hinv11 s11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_add s12 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v7 h_v8 h_v14 dropping h_v16 h_v17 he_v18 hinv12 e_v18 s12 v16 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_extract s13 e_v19 (by rw [he_v19]; rfl) h_v8 h_v14 h_v18 hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v7 dropping h_v14 h_v18 h_v8 he_v19 hinv13 e_v19 s13 v14 v18 v8
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_eq s14 e_v20 (by rw [he_v20]; rfl) h_v7 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying dropping h_v19 h_v7 he_v20 hinv14 e_v20 s14 v19 v7
  case_done hinv15 hG with h_v20 in EoCases.__run_evaluate.case_36 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 36 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_36_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_36_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_36 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_36 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_36_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2esuffixof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_suffixof) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_36
  · simp only [ite_true]
    exact case_36_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_37_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_37_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_37 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_37 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_37_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_37
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_37
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_37
  store_step with CtorSpec.eo_str_2eindexof.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_37
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_neg s2 e_v11 (by rw [he_v11]; rfl) h_v10 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 he_v11 hinv2 e_v11 s2 v10
  have h_ite_v46 := (show if_30_eo__24run_5fevaluate s3 v11 v2 v8 v5 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_30_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s3 1#u32 (-1) (by rfl) hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v11 v11
      ite_done hinv4 hG with (eo_ite_true_rep _ hx_12 h_v12)
    · ite_branch hbv_12
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v11 v11
      store_step with ih.eo__24run_5fevaluate s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v13 dropping
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_len s5 e_v15 (by rw [he_v15]; rfl) h_v14 hinv5 h64 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 h_v13 dropping h_v14 he_v15 hinv5 e_v15 s5 v14
      step as ⟨e_v16, he_v16⟩
      store_step with Store.builtin_spec_gt s6 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv6 h64 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v13 h_v15 he_v16 hinv6 e_v16 s6 v13 v15
      have h_ite_v45 := (show if_29_eo__24run_5fevaluate s7 v16 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_29_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        rcases Store.boolean_value_term h_v16 with ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩ | ⟨hx_17, hbv_17⟩
        · ite_branch hbv_17
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s7 1#u32 (-1) (by rfl) hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v16 v16
          ite_done hinv8 hG with (eo_ite_true_rep _ hx_17 h_v17)
        · ite_branch hbv_17
          store_step with ih.eo__24run_5fevaluate s7 v8 _ hinv7 h64 (hG.rem hrem) h_v8 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v16 v16
          store_step with ih.eo__24run_5fevaluate s8 v8 _ hinv8 h64 (hG.rem hrem) h_v8 as ⟨v19, s9, hinv9, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v18 dropping
          step as ⟨e_v20, he_v20⟩
          store_step with Store.builtin_spec_len s9 e_v20 (by rw [he_v20]; rfl) h_v19 hinv9 h64 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v18 dropping h_v19 he_v20 hinv9 e_v20 s9 v19
          step as ⟨e_v21, he_v21⟩
          store_step with Store.builtin_spec_extract s10 e_v21 (by rw [he_v21]; rfl) h_v18 h_v2 h_v20 hinv10 h64 as ⟨v21, s11, hinv11, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v18 h_v20 he_v21 hinv10 e_v21 s10 v18 v20
          step as ⟨e_v22, he_v22⟩
          store_step with Store.builtin_spec_to_str s11 e_v22 (by rw [he_v22]; rfl) h_v21 hinv11 h64 as ⟨v22, s12, hinv12, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v21 he_v22 hinv11 e_v22 s11 v21
          store_step with ih.eo__24run_5fevaluate s12 v5 _ hinv12 h64 (hG.rem hrem) h_v5 as ⟨v23, s13, hinv13, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v22 dropping hinv12 s12
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_to_str s13 e_v24 (by rw [he_v24]; rfl) h_v23 hinv13 h64 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v22 dropping h_v23 he_v24 hinv13 e_v24 s13 v23
          step as ⟨e_v25, he_v25⟩
          store_step with Store.builtin_spec_find s14 e_v25 (by rw [he_v25]; rfl) h_v22 h_v24 hinv14 h64 as ⟨v25, s15, hinv15, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v22 h_v24 he_v25 hinv14 e_v25 s14 v22 v24
          step as ⟨e_v26, he_v26⟩
          store_step with Store.builtin_spec_is_neg s15 e_v26 (by rw [he_v26]; rfl) h_v25 hinv15 h64 as ⟨v26, s16, hinv16, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v25 he_v26 hinv15 e_v26 s15 v25
          have h_ite_v44 := (show if_28_eo__24run_5fevaluate s16 v26 v8 v2 v5 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_28_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s16
            rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
            · ite_branch hbv_27
              store_step with ih.eo__24run_5fevaluate s16 v8 _ hinv16 h64 (hG.rem hrem) h_v8 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v26 v26
              store_step with ih.eo__24run_5fevaluate s17 v8 _ hinv17 h64 (hG.rem hrem) h_v8 as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 dropping
              step as ⟨e_v29, he_v29⟩
              store_step with Store.builtin_spec_len s18 e_v29 (by rw [he_v29]; rfl) h_v28 hinv18 h64 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v27 dropping h_v28 he_v29 e_v29 v28
              step as ⟨e_v30, he_v30⟩
              store_step with Store.builtin_spec_extract s19 e_v30 (by rw [he_v30]; rfl) h_v27 h_v2 h_v29 hinv19 h64 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v27 h_v29 he_v30 e_v30 v27 v29
              step as ⟨e_v31, he_v31⟩
              store_step with Store.builtin_spec_to_str s20 e_v31 (by rw [he_v31]; rfl) h_v30 hinv20 h64 as ⟨v31, s21, hinv21, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v30 he_v31 e_v31 v30
              store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v32, s22, hinv22, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v31 dropping
              step as ⟨e_v33, he_v33⟩
              store_step with Store.builtin_spec_to_str s22 e_v33 (by rw [he_v33]; rfl) h_v32 hinv22 h64 as ⟨v33, s23, hinv23, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 h_v31 dropping h_v32 he_v33 e_v33 v32
              step as ⟨e_v34, he_v34⟩
              store_step with Store.builtin_spec_find s23 e_v34 (by rw [he_v34]; rfl) h_v31 h_v33 hinv23 h64 as ⟨v34, s24, hinv24, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v31 h_v33 he_v34 e_v34 v31 v33
              ite_done hinv24 hG with (eo_ite_true_rep _ hx_27 h_v34)
            · ite_branch hbv_27
              store_step with ih.eo__24run_5fevaluate s16 v8 _ hinv16 h64 (hG.rem hrem) h_v8 as ⟨v35, s17, hinv17, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v26 v26
              store_step with ih.eo__24run_5fevaluate s17 v8 _ hinv17 h64 (hG.rem hrem) h_v8 as ⟨v36, s18, hinv18, h_v36⟩ growing hG carrying h_v2 h_v5 h_v35 dropping h_v8 v8
              step as ⟨e_v37, he_v37⟩
              store_step with Store.builtin_spec_len s18 e_v37 (by rw [he_v37]; rfl) h_v36 hinv18 h64 as ⟨v37, s19, hinv19, h_v37⟩ growing hG carrying h_v2 h_v5 h_v35 dropping h_v36 he_v37 hinv18 e_v37 s18 v36
              step as ⟨e_v38, he_v38⟩
              store_step with Store.builtin_spec_extract s19 e_v38 (by rw [he_v38]; rfl) h_v35 h_v2 h_v37 hinv19 h64 as ⟨v38, s20, hinv20, h_v38⟩ growing hG carrying h_v2 h_v5 dropping h_v35 h_v37 he_v38 hinv19 e_v38 s19 v35 v37
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_to_str s20 e_v39 (by rw [he_v39]; rfl) h_v38 hinv20 h64 as ⟨v39, s21, hinv21, h_v39⟩ growing hG carrying h_v2 h_v5 dropping h_v38 he_v39 hinv20 e_v39 s20 v38
              store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v40, s22, hinv22, h_v40⟩ growing hG carrying h_v2 h_v39 dropping h_v5 hinv21 s21 v5
              step as ⟨e_v41, he_v41⟩
              store_step with Store.builtin_spec_to_str s22 e_v41 (by rw [he_v41]; rfl) h_v40 hinv22 h64 as ⟨v41, s23, hinv23, h_v41⟩ growing hG carrying h_v2 h_v39 dropping h_v40 he_v41 hinv22 e_v41 s22 v40
              step as ⟨e_v42, he_v42⟩
              store_step with Store.builtin_spec_find s23 e_v42 (by rw [he_v42]; rfl) h_v39 h_v41 hinv23 h64 as ⟨v42, s24, hinv24, h_v42⟩ growing hG carrying h_v2 dropping h_v39 h_v41 he_v42 hinv23 e_v42 s23 v39 v41
              step as ⟨e_v43, he_v43⟩
              store_step with Store.builtin_spec_add s24 e_v43 (by rw [he_v43]; rfl) h_v2 h_v42 hinv24 h64 as ⟨v43, s25, hinv25, h_v43⟩ growing hG carrying dropping h_v2 h_v42 he_v43 hinv24 e_v43 s24 v2 v42
              ite_done hinv25 hG with (eo_ite_false_rep _ hx_27 h_v43)
            · ite_branch hbv_27
              ite_stuck hinv16 hG with hx_27)
          store_step with h_ite_v44 as ⟨v44, s17, hinv17, h_v44⟩ growing hG carrying dropping h_ite_v44 h_v2 h_v26 h_v5 h_v8 hinv16 s16 v2 v26 v5 v8
          ite_done hinv17 hG with (eo_ite_false_rep _ hx_17 h_v44)
        · ite_branch hbv_17
          ite_stuck hinv7 hG with hx_17)
      store_step with h_ite_v45 as ⟨v45, s8, hinv8, h_v45⟩ growing hG carrying dropping h_ite_v45 h_v16 h_v2 h_v5 h_v8 hinv7 s7 v16 v2 v5 v8
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_12 h_v45)
    · ite_branch hbv_12
      ite_stuck hinv3 hG with hx_12)
  store_step with h_ite_v46 as ⟨v46, s4, hinv4, h_v46⟩ growing hG carrying dropping h_ite_v46 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v46 in EoCases.__run_evaluate.case_37 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 37 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_37_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_37_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_37 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_37 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_37_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eindexof as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_37
  · simp only [ite_true]
    exact case_37_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_38_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_38_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_38 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_38 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_38_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_38
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_38
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_len s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 1#u32 (1) (by rfl) hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v5 dropping hinv3 s3
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_eq s4 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v5 h_v6 he_v7 hinv4 e_v7 s4 v5 v6
  have h_ite_v18 := (show if_32_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_32_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_to_z s6 e_v9 (by rw [he_v9]; rfl) h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 dropping h_v8 he_v9 e_v9 v8
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_8 h_v9)
    · ite_branch hbv_8
      store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying h_v2 dropping h_v7 v7
      step as ⟨e_v11, he_v11⟩
      store_step with Store.builtin_spec_len s6 e_v11 (by rw [he_v11]; rfl) h_v10 hinv6 h64 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying h_v2 dropping h_v10 he_v11 e_v11 v10
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_is_z s7 e_v12 (by rw [he_v12]; rfl) h_v11 hinv7 h64 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying h_v2 dropping h_v11 he_v12 hinv7 e_v12 s7 v11
      have h_ite_v17 := (show if_31_eo__24run_5fevaluate s8 v12 v2 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_31_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_term h_v12 with ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩ | ⟨hx_13, hbv_13⟩
        · ite_branch hbv_13
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s8 1#u32 (-1) (by rfl) hinv8 h64 as ⟨v13, s9, hinv9, h_v13⟩ growing hG carrying h_v2 dropping h_v12 v12
          ite_done hinv9 hG with (eo_ite_true_rep _ hx_13 h_v13)
        · ite_branch hbv_13
          store_step with CtorSpec.eo_str_2eto_5fcode.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 dropping h_v12 v12
          store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v14 dropping h_v2 v2
          store_step with Store.apply_mk_rep s10 v14 v15 _ _ hinv10 h64 h_v14 h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_v14 h_v15 hinv10 s10 v14 v15
          ite_done hinv11 hG with (eo_ite_false_rep _ hx_13 h_v16)
        · ite_branch hbv_13
          ite_stuck hinv8 hG with hx_13)
      store_step with h_ite_v17 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying dropping h_ite_v17 h_v12 h_v2 hinv8 s8 v12 v2
      ite_done hinv9 hG with (eo_ite_false_rep _ hx_8 h_v17)
    · ite_branch hbv_8
      ite_stuck hinv5 hG with hx_8)
  store_step with h_ite_v18 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v2 h_v7 hinv5 s5 v2 v7
  case_done hinv6 hG with h_v18 in EoCases.__run_evaluate.case_38 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 38 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_38_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_38_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_38 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_38 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_38_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_38
  · simp only [ite_true]
    exact case_38_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_39_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_39_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_39 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_39_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_39
  store_step with CtorSpec.eo_str_2efrom_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_39
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v28 := (show if_37_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_37_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_is_z s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      have h_ite_v22 := (show if_35_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_35_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, Std.bind_ok]
          rw [max_code_point_int]
          store_step with Store.literal_numeral_spec s5 196607 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
          replace h_v8 := Represents.rep_of_eq h_v8 (y := Eo.Term.Numeral SmtEval.native_z_max_code_point) rfl
          store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v8 dropping
          step as ⟨e_v10, he_v10⟩
          store_step with Store.builtin_spec_eq s7 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 dropping h_v8 h_v9 he_v10 e_v10 v8 v9
          have h_ite_v15 := (show if_33_eo__24run_5fevaluate s8 v10 v2 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_33_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s8
            rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
            · ite_branch hbv_11
              store_step with Store.literal_boolean_spec s8 true hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
              ite_done hinv9 hG with (eo_ite_true_rep _ hx_11 h_v11)
            · ite_branch hbv_11
              try simp only [num.Integer.from_u32_spec, Std.bind_ok]
              rw [max_code_point_int]
              store_step with Store.literal_numeral_spec s8 196607 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v2 dropping h_v10 v10
              replace h_v12 := Represents.rep_of_eq h_v12 (y := Eo.Term.Numeral SmtEval.native_z_max_code_point) rfl
              store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying h_v2 h_v12 dropping
              step as ⟨e_v14, he_v14⟩
              store_step with Store.builtin_spec_gt s10 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv10 h64 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying h_v2 dropping h_v12 h_v13 he_v14 e_v14 v12 v13
              ite_done hinv11 hG with (eo_ite_false_rep _ hx_11 h_v14)
            · ite_branch hbv_11
              ite_stuck hinv8 hG with hx_11)
          store_step with h_ite_v15 as ⟨v15, s9, hinv9, h_v15⟩ growing hG carrying h_v2 dropping h_ite_v15 h_v10 hinv8 s8 v10
          have h_ite_v20 := (show if_34_eo__24run_5fevaluate s9 v15 v2 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_34_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s9
            rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
            · ite_branch hbv_16
              store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying h_v2 dropping h_v15 v15
              step as ⟨e_v17, he_v17⟩
              store_step with Store.builtin_spec_is_neg s10 e_v17 (by rw [he_v17]; rfl) h_v16 hinv10 h64 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_v2 dropping h_v16 he_v17 e_v17 v16
              step as ⟨e_v18, he_v18⟩
              store_step with Store.builtin_spec_not s11 e_v18 (by rw [he_v18]; rfl) h_v17 hinv11 h64 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_v2 dropping h_v17 he_v18 hinv11 e_v18 s11 v17
              ite_done hinv12 hG with (eo_ite_true_rep _ hx_16 h_v18)
            · ite_branch hbv_16
              store_step with Store.literal_boolean_spec s9 false hinv9 h64 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v2 dropping h_v15 v15
              ite_done hinv10 hG with (eo_ite_false_rep _ hx_16 h_v19)
            · ite_branch hbv_16
              ite_stuck hinv9 hG with hx_16)
          store_step with h_ite_v20 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v2 dropping h_ite_v20 h_v15 hinv9 s9 v15
          ite_done hinv10 hG with (eo_ite_true_rep _ hx_8 h_v20)
        · ite_branch hbv_8
          store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v21, s6, hinv6, h_v21⟩ growing hG carrying h_v2 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_false_rep _ hx_8 h_v21)
        · ite_branch hbv_8
          ite_stuck hinv5 hG with hx_8)
      store_step with h_ite_v22 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying h_v2 dropping h_ite_v22 h_v7 v7
      have h_ite_v25 := (show if_36_eo__24run_5fevaluate s6 v22 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_36_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
        · ite_branch hbv_23
          step as ⟨e_v23, he_v23⟩
          store_step with Store.builtin_spec_to_str s6 e_v23 (by rw [he_v23]; rfl) h_v2 hinv6 h64 as ⟨v23, s7, hinv7, h_v23⟩ growing hG carrying h_v2 dropping h_v22 he_v23 e_v23 v22
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_23 h_v23)
        · ite_branch hbv_23
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s6 _ _ rfl hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 dropping h_v22 v22
          ite_done hinv7 hG with (eo_ite_false_rep _ hx_23 h_v24)
        · ite_branch hbv_23
          ite_stuck hinv6 hG with hx_23)
      store_step with h_ite_v25 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying h_v2 dropping h_ite_v25 h_v22 hinv6 s6 v22
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_6 h_v25)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2efrom_5fcode.constant s3 hinv3 h64 as ⟨v26, s4, hinv4, h_v26⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with Store.apply_rep s4 v26 v2 _ _ hinv4 h64 h_v26 h_v2 (by ns_tac) (by ns_tac) as ⟨v27, s5, hinv5, h_v27⟩ growing hG carrying dropping h_v2 h_v26 v2 v26
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_6 h_v27)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v28 as ⟨v28, s4, hinv4, h_v28⟩ growing hG carrying dropping h_ite_v28 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v28 in EoCases.__run_evaluate.case_39 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 39 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_39_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_39_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_39 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_39_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_39
  · simp only [ite_true]
    exact case_39_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_40_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_40_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_40 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_40 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_40_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_40
  store_step with CtorSpec.eo_str_2eto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_40
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_str s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v23 := (show if_39_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_39_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s4 _ _ rfl hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_eq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v6 h_v7 he_v8 e_v8 v6 v7
      have h_ite_v19 := (show if_38_eo__24run_5fevaluate s6 v8 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_38_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s6 1#u32 (-1) (by rfl) hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 dropping h_v8 v8
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 dropping h_v8 v8
          store_step with CtorSpec.eo_str_2e_2b_2b.constant s7 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 h_v10 dropping
          store_step with ih.eo__24run_5fevaluate s8 v2 _ hinv8 h64 (hG.rem hrem) h_v2 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v2 h_v10 h_v11 dropping hinv8 s8
          step as ⟨e_v13, he_v13⟩
          store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying h_v2 h_v10 dropping h_v11 h_v12 he_v13 hinv9 e_v13 s9 v11 v12
          store_step with ih.eo__24str_5fflatten s10 v13 _ hinv10 h64 (hG.rem hrem) h_v13 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying h_v2 h_v10 dropping h_v13 hinv10 s10 v13
          step as ⟨e_v15, he_v15⟩
          store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s11 e_v15 (by rw [he_v15]; rfl) h_v10 h_v14 hinv11 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v15, s12, hinv12, h_v15⟩ growing hG carrying h_v2 dropping h_v10 h_v14 he_v15 hinv11 e_v15 s11 v10 v14
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s12 1#u32 (1) (by rfl) hinv12 h64 as ⟨v16, s13, hinv13, h_v16⟩ growing hG carrying h_v2 h_v15 dropping hinv12 s12
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v17, s14, hinv14, h_v17⟩ growing hG carrying h_v2 h_v15 h_v16 dropping hinv13 s13
          store_step with ih.eo__24str_5fto_5fint_5feval_5frec s14 v15 v16 v17 _ _ _ hinv14 h64 (hG.rem hrem) h_v15 h_v16 h_v17 as ⟨v18, s15, hinv15, h_v18⟩ growing hG carrying h_v2 dropping h_v15 h_v16 h_v17 hinv14 s14 v15 v16 v17
          ite_done hinv15 hG with (eo_ite_false_rep _ hx_9 h_v18)
        · ite_branch hbv_9
          ite_stuck hinv6 hG with hx_9)
      store_step with h_ite_v19 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v2 dropping h_ite_v19 h_v8 v8
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_6 h_v19)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2eto_5fint.constant s3 hinv3 h64 as ⟨v20, s4, hinv4, h_v20⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v21, s5, hinv5, h_v21⟩ growing hG carrying h_v20 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v20 v21 _ _ hinv5 h64 h_v20 h_v21 as ⟨v22, s6, hinv6, h_v22⟩ growing hG carrying dropping h_v20 h_v21 hinv5 s5 v20 v21
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v22)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v23 as ⟨v23, s4, hinv4, h_v23⟩ growing hG carrying dropping h_ite_v23 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v23 in EoCases.__run_evaluate.case_40 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 40 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_40_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_40_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_40 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_40 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_40_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_40
  · simp only [ite_true]
    exact case_40_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_41_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_41_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_41 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_41 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_41_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_41
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_41
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v34 := (show if_42_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_42_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_is_neg s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 dropping h_v6 he_v7 e_v7 v6
      have h_ite_v30 := (show if_41_eo__24run_5fevaluate s5 v7 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_41_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
        · ite_branch hbv_8
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v7 v7
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_8 h_v8)
        · ite_branch hbv_8
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s5 10#u32 (10) (by rfl) hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v2 dropping h_v7 v7
          store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 h_v9 dropping
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_log s7 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v9 he_v11 hinv7 e_v11 s7 v10 v9
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s8 1#u32 (1) (by rfl) hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v2 h_v11 dropping hinv8 s8
          step as ⟨e_v13, he_v13⟩
          store_step with Store.builtin_spec_add s9 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv9 h64 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying h_v2 dropping h_v11 h_v12 he_v13 hinv9 e_v13 s9 v11 v12
          step as ⟨e_v14, he_v14⟩
          store_step with Store.builtin_spec_is_neg s10 e_v14 (by rw [he_v14]; rfl) h_v13 hinv10 h64 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying h_v2 dropping h_v13 he_v14 hinv10 e_v14 s10 v13
          store_step with Store.literal_boolean_spec s11 false hinv11 h64 as ⟨v15, s12, hinv12, h_v15⟩ growing hG carrying h_v2 h_v14 dropping hinv11 s11
          have h_req_v26 := (show requires_40_eo__24run_5fevaluate s12 v14 v15 v2 ⦃ r s' => s'.Inv ∧ s12.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold requires_40_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s12
            req_same v14 v15 with h_v14 h_v15 using hinv12 hG
            req_stuck h_v14 as hq_v14 using hinv12 hG
            store_step with CtorSpec.eo__40_40TypedList_2econs.constant s12 hinv12 h64 as ⟨v16, s13, hinv13, h_v16⟩ growing hG carrying h_v2 dropping h_v14 h_v15 hinv12 s12 v14 v15
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v17, s14, hinv14, h_v17⟩ growing hG carrying h_v2 h_v16 dropping hinv13 s13
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s14 10#u32 (10) (by rfl) hinv14 h64 as ⟨v18, s15, hinv15, h_v18⟩ growing hG carrying h_v2 h_v16 h_v17 dropping hinv14 s14
            store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v19, s16, hinv16, h_v19⟩ growing hG carrying h_v2 h_v16 h_v17 h_v18 dropping hinv15 s15
            step as ⟨e_v20, he_v20⟩
            store_step with Store.builtin_spec_log s16 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv16 h64 as ⟨v20, s17, hinv17, h_v20⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v18 h_v19 he_v20 hinv16 e_v20 s16 v18 v19
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s17 1#u32 (1) (by rfl) hinv17 h64 as ⟨v21, s18, hinv18, h_v21⟩ growing hG carrying h_v2 h_v16 h_v17 h_v20 dropping hinv17 s17
            step as ⟨e_v22, he_v22⟩
            store_step with Store.builtin_spec_add s18 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv18 h64 as ⟨v22, s19, hinv19, h_v22⟩ growing hG carrying h_v2 h_v16 h_v17 dropping h_v20 h_v21 he_v22 hinv18 e_v22 s18 v20 v21
            step as ⟨e_v23, he_v23⟩
            store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s19 e_v23 (by rw [he_v23]; rfl) h_v16 h_v17 h_v22 hinv19 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v23, s20, hinv20, h_v23⟩ growing hG carrying h_v2 dropping h_v16 h_v17 h_v22 he_v23 hinv19 e_v23 s19 v16 v17 v22
            try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
            store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by rfl) hinv20 h64 as ⟨v24, s21, hinv21, h_v24⟩ growing hG carrying h_v2 h_v23 dropping hinv20 s20
            store_step with ih.eo__24iota_5frec s21 v23 v24 _ _ hinv21 h64 (hG.rem hrem) h_v23 h_v24 as ⟨v25, s22, hinv22, h_v25⟩ growing hG carrying h_v2 dropping h_v23 h_v24 hinv21 s21 v23 v24
            req_done hinv22 hG with h_v25 using hq_v14)
          store_step with h_req_v26 as ⟨v26, s23, hinv23, h_v26⟩ growing hG carrying h_v2 dropping h_req_v26 h_v14 h_v15 hinv12 s12 v14 v15
          store_step with ih.eo__24run_5fevaluate s23 v2 _ hinv23 h64 (hG.rem hrem) h_v2 as ⟨v27, s24, hinv24, h_v27⟩ growing hG carrying h_v2 h_v26 dropping hinv23 s23
          try simp only [eostring.EoString.from_code_points, Std.bind_ok]
          store_step with Store.literal_str_vec_spec s24 _ _ rfl hinv24 h64 as ⟨v28, s25, hinv25, h_v28⟩ growing hG carrying h_v2 h_v26 h_v27 dropping hinv24 s24
          store_step with ih.eo__24str_5ffrom_5fint_5feval_5frec s25 v26 v27 v28 _ _ _ hinv25 h64 (hG.rem hrem) h_v26 h_v27 h_v28 as ⟨v29, s26, hinv26, h_v29⟩ growing hG carrying h_v2 dropping h_v26 h_v27 h_v28 hinv25 s25 v26 v27 v28
          ite_done hinv26 hG with (eo_ite_false_rep _ hx_8 h_v29)
        · ite_branch hbv_8
          ite_stuck hinv5 hG with hx_8)
      store_step with h_ite_v30 as ⟨v30, s6, hinv6, h_v30⟩ growing hG carrying h_v2 dropping h_ite_v30 h_v7 v7
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_6 h_v30)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2efrom_5fint.constant s3 hinv3 h64 as ⟨v31, s4, hinv4, h_v31⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v32, s5, hinv5, h_v32⟩ growing hG carrying h_v31 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v31 v32 _ _ hinv5 h64 h_v31 h_v32 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying dropping h_v31 h_v32 hinv5 s5 v31 v32
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v33)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v34 as ⟨v34, s4, hinv4, h_v34⟩ growing hG carrying dropping h_ite_v34 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v34 in EoCases.__run_evaluate.case_41 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 41 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_41_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_41_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_41 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_41 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_41_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_41
  · simp only [ite_true]
    exact case_41_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_42_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_42_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_42 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_42 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_42_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_42
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_42
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_42
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_is_str s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_is_str s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_and s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  have h_ite_v26 := (show if_43_eo__24run_5fevaluate s6 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_43_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24run_5fevaluate s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v12 dropping
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v13 he_v14 e_v14 v12 v13
      store_step with ih.eo__24str_5fflatten s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v14 v14
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v15 dropping
      store_step with ih.eo__24run_5fevaluate s11 v2 _ hinv11 h64 (hG.rem hrem) h_v2 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v15 h_v16 dropping
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s12 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv12 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v15 dropping h_v16 h_v17 he_v18 hinv12 e_v18 s12 v16 v17
      store_step with ih.eo__24str_5fflatten s13 v18 _ hinv13 h64 (hG.rem hrem) h_v18 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v15 dropping h_v18 hinv13 s13 v18
      store_step with ih.eo__24str_5fleq_5feval_5frec s14 v15 v19 _ _ hinv14 h64 (hG.rem hrem) h_v15 h_v19 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v15 h_v19 hinv14 s14 v15 v19
      ite_done hinv15 hG with (eo_ite_true_rep _ hx_12 h_v20)
    · ite_branch hbv_12
      store_step with CtorSpec.eo_str_2e_3c_3d.constant s6 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24run_5fevaluate s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v21 dropping h_v5 v5
      store_step with Store.apply_mk_rep s8 v21 v22 _ _ hinv8 h64 h_v21 h_v22 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 dropping h_v21 h_v22 hinv8 s8 v21 v22
      store_step with ih.eo__24run_5fevaluate s9 v2 _ hinv9 h64 (hG.rem hrem) h_v2 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v23 dropping h_v2 hinv9 s9 v2
      store_step with Store.apply_mk_rep s10 v23 v24 _ _ hinv10 h64 h_v23 h_v24 as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying dropping h_v23 h_v24 hinv10 s10 v23 v24
      ite_done hinv11 hG with (eo_ite_false_rep _ hx_12 h_v25)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v26 as ⟨v26, s7, hinv7, h_v26⟩ growing hG carrying dropping h_ite_v26 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v26 in EoCases.__run_evaluate.case_42 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 42 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_42_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_42_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_42 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_42 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_42_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_42
  · simp only [ite_true]
    exact case_42_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_43_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_43_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_43 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_43 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_43_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_43
  store_step with CtorSpec.eo_str_2eto_5flower.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_43
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_str s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v15 := (show if_44_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_44_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v6 h_v7 he_v8 e_v8 v6 v7
      store_step with ih.eo__24str_5fflatten s6 v8 _ hinv6 h64 (hG.rem hrem) h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 dropping h_v8 v8
      store_step with Store.literal_boolean_spec s7 true hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v9 dropping hinv7 s7
      store_step with ih.eo__24str_5fcase_5fconv_5frec s8 v9 v10 _ _ hinv8 h64 (hG.rem hrem) h_v9 h_v10 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v9 hinv8 s8 v10 v9
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2eto_5flower.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v12 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v12 v13 _ _ hinv5 h64 h_v12 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv5 s5 v12 v13
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v14)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v15 in EoCases.__run_evaluate.case_43 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 43 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_43_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_43_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_43 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_43 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_43_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5flower as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_lower) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_43
  · simp only [ite_true]
    exact case_43_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_44_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_44_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_44 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_44 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_44_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_44
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_44
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_str s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v15 := (show if_45_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_45_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v6 h_v7 he_v8 e_v8 v6 v7
      store_step with ih.eo__24str_5fflatten s6 v8 _ hinv6 h64 (hG.rem hrem) h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 dropping h_v8 v8
      store_step with Store.literal_boolean_spec s7 false hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v9 dropping hinv7 s7
      store_step with ih.eo__24str_5fcase_5fconv_5frec s8 v9 v10 _ _ hinv8 h64 (hG.rem hrem) h_v9 h_v10 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 dropping h_v10 h_v9 hinv8 s8 v10 v9
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2eto_5fupper.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v12 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v12 v13 _ _ hinv5 h64 h_v12 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv5 s5 v12 v13
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v14)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v15 in EoCases.__run_evaluate.case_44 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 44 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_44_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_44_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_44 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_44 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_44_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fupper as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_upper) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_44
  · simp only [ite_true]
    exact case_44_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_45_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_45_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_45 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_45 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_45_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_45
  store_step with CtorSpec.eo_str_2erev.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_45
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_is_str s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  have h_ite_v18 := (show if_46_eo__24run_5fevaluate s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_46_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 h_v6 h_v7 dropping
      store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 h_v6 h_v7 h_v8 dropping
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s7 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v2 h_v6 h_v7 dropping h_v8 h_v9 he_v10 hinv7 e_v10 s7 v8 v9
      store_step with ih.eo__24str_5fflatten s8 v10 _ hinv8 h64 (hG.rem hrem) h_v10 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_v2 h_v6 h_v7 dropping h_v10 hinv8 s8 v10
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s9 e_v12 (by rw [he_v12]; rfl) h_v7 h_v11 hinv9 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_v2 h_v6 dropping h_v11 h_v7 he_v12 hinv9 e_v12 s9 v11 v7
      store_step with ih.eo__24str_5fcollect s10 v12 _ hinv10 h64 (hG.rem hrem) h_v12 as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_v2 h_v6 dropping h_v12 hinv10 s10 v12
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s11 e_v14 (by rw [he_v14]; rfl) h_v6 h_v13 hinv11 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_v2 dropping h_v13 h_v6 he_v14 hinv11 e_v14 s11 v13 v6
      ite_done hinv12 hG with (eo_ite_true_rep _ hx_6 h_v14)
    · ite_branch hbv_6
      store_step with CtorSpec.eo_str_2erev.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 dropping h_v5 v5
      store_step with ih.eo__24run_5fevaluate s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v15 dropping h_v2 v2
      store_step with Store.apply_mk_rep s5 v15 v16 _ _ hinv5 h64 h_v15 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v15 h_v16 hinv5 s5 v15 v16
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_6 h_v17)
    · ite_branch hbv_6
      ite_stuck hinv3 hG with hx_6)
  store_step with h_ite_v18 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v18 in EoCases.__run_evaluate.case_45 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 45 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_45_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_45_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_45 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_45 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_45_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2erev as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_rev) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_45
  · simp only [ite_true]
    exact case_45_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_46_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_46_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_46 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_46 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_46_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_46
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_46
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_46
  store_step with CtorSpec.eo_str_2eupdate.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_46
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v7 h_v9 hinv1 s1 v7 v9
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 dropping hinv2 s2
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_gt s3 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 he_v12 hinv3 e_v12 s3 v10 v11
  store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping hinv4 s4
  store_step with ih.eo__24run_5fevaluate s5 v8 _ hinv5 h64 (hG.rem hrem) h_v8 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 h_v13 dropping hinv5 s5
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_len s6 e_v15 (by rw [he_v15]; rfl) h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_v14 he_v15 hinv6 e_v15 s6 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_gt s7 e_v16 (by rw [he_v16]; rfl) h_v13 h_v15 hinv7 h64 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v12 dropping h_v13 h_v15 he_v16 hinv7 e_v16 s7 v13 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_or s8 e_v17 (by rw [he_v17]; rfl) h_v12 h_v16 hinv8 h64 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v12 h_v16 he_v17 hinv8 e_v17 s8 v12 v16
  have h_ite_v45 := (show if_49_eo__24run_5fevaluate s9 v17 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_49_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s9
    rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
    · ite_branch hbv_18
      store_step with ih.eo__24run_5fevaluate s9 v8 _ hinv9 h64 (hG.rem hrem) h_v8 as ⟨v18, s10, hinv10, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v17 v17
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_18 h_v18)
    · ite_branch hbv_18
      store_step with ih.eo__24run_5fevaluate s9 v8 _ hinv9 h64 (hG.rem hrem) h_v8 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v17 v17
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s10 0#u32 (0) (by rfl) hinv10 h64 as ⟨v20, s11, hinv11, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping
      store_step with ih.eo__24run_5fevaluate s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v21, s12, hinv12, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 h_v20 dropping hinv11 s11
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s12 1#u32 (-1) (by rfl) hinv12 h64 as ⟨v22, s13, hinv13, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 h_v20 h_v21 dropping hinv12 s12
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_add s13 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv13 h64 as ⟨v23, s14, hinv14, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 h_v20 dropping h_v21 h_v22 he_v23 hinv13 e_v23 s13 v21 v22
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_extract s14 e_v24 (by rw [he_v24]; rfl) h_v19 h_v20 h_v23 hinv14 h64 as ⟨v24, s15, hinv15, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v19 h_v20 h_v23 he_v24 hinv14 e_v24 s14 v19 v20 v23
      store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 dropping hinv15 s15
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 dropping hinv16 s16
      store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v27, s18, hinv18, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 dropping hinv17 s17
      step as ⟨e_v28, he_v28⟩
      store_step with Store.builtin_spec_neg s18 e_v28 (by rw [he_v28]; rfl) h_v27 hinv18 h64 as ⟨v28, s19, hinv19, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 dropping h_v27 he_v28 hinv18 e_v28 s18 v27
      store_step with ih.eo__24run_5fevaluate s19 v8 _ hinv19 h64 (hG.rem hrem) h_v8 as ⟨v29, s20, hinv20, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 h_v28 dropping hinv19 s19
      step as ⟨e_v30, he_v30⟩
      store_step with Store.builtin_spec_len s20 e_v30 (by rw [he_v30]; rfl) h_v29 hinv20 h64 as ⟨v30, s21, hinv21, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 h_v28 dropping h_v29 he_v30 hinv20 e_v30 s20 v29
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_add s21 e_v31 (by rw [he_v31]; rfl) h_v28 h_v30 hinv21 h64 as ⟨v31, s22, hinv22, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 dropping h_v28 h_v30 he_v31 hinv21 e_v31 s21 v28 v30
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s22 1#u32 (-1) (by rfl) hinv22 h64 as ⟨v32, s23, hinv23, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 h_v31 dropping hinv22 s22
      step as ⟨e_v33, he_v33⟩
      store_step with Store.builtin_spec_add s23 e_v33 (by rw [he_v33]; rfl) h_v31 h_v32 hinv23 h64 as ⟨v33, s24, hinv24, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 h_v25 h_v26 dropping h_v31 h_v32 he_v33 hinv23 e_v33 s23 v31 v32
      step as ⟨e_v34, he_v34⟩
      store_step with Store.builtin_spec_extract s24 e_v34 (by rw [he_v34]; rfl) h_v25 h_v26 h_v33 hinv24 h64 as ⟨v34, s25, hinv25, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 h_v24 dropping h_v25 h_v26 h_v33 he_v34 hinv24 e_v34 s24 v25 v26 v33
      step as ⟨e_v35, he_v35⟩
      store_step with Store.builtin_spec_concat s25 e_v35 (by rw [he_v35]; rfl) h_v24 h_v34 hinv25 h64 as ⟨v35, s26, hinv26, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v24 h_v34 he_v35 hinv25 e_v35 s25 v24 v34
      store_step with ih.eo__24run_5fevaluate s26 v8 _ hinv26 h64 (hG.rem hrem) h_v8 as ⟨v36, s27, hinv27, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 h_v35 dropping hinv26 s26
      store_step with ih.eo__24run_5fevaluate s27 v5 _ hinv27 h64 (hG.rem hrem) h_v5 as ⟨v37, s28, hinv28, h_v37⟩ growing hG carrying h_v2 h_v8 h_v35 h_v36 dropping h_v5 hinv27 s27 v5
      store_step with ih.eo__24run_5fevaluate s28 v2 _ hinv28 h64 (hG.rem hrem) h_v2 as ⟨v38, s29, hinv29, h_v38⟩ growing hG carrying h_v8 h_v35 h_v36 h_v37 dropping h_v2 hinv28 s28 v2
      step as ⟨e_v39, he_v39⟩
      store_step with Store.builtin_spec_len s29 e_v39 (by rw [he_v39]; rfl) h_v38 hinv29 h64 as ⟨v39, s30, hinv30, h_v39⟩ growing hG carrying h_v8 h_v35 h_v36 h_v37 dropping h_v38 he_v39 hinv29 e_v39 s29 v38
      step as ⟨e_v40, he_v40⟩
      store_step with Store.builtin_spec_add s30 e_v40 (by rw [he_v40]; rfl) h_v37 h_v39 hinv30 h64 as ⟨v40, s31, hinv31, h_v40⟩ growing hG carrying h_v8 h_v35 h_v36 dropping h_v37 h_v39 he_v40 hinv30 e_v40 s30 v37 v39
      store_step with ih.eo__24run_5fevaluate s31 v8 _ hinv31 h64 (hG.rem hrem) h_v8 as ⟨v41, s32, hinv32, h_v41⟩ growing hG carrying h_v35 h_v36 h_v40 dropping h_v8 hinv31 s31 v8
      step as ⟨e_v42, he_v42⟩
      store_step with Store.builtin_spec_len s32 e_v42 (by rw [he_v42]; rfl) h_v41 hinv32 h64 as ⟨v42, s33, hinv33, h_v42⟩ growing hG carrying h_v35 h_v36 h_v40 dropping h_v41 he_v42 hinv32 e_v42 s32 v41
      step as ⟨e_v43, he_v43⟩
      store_step with Store.builtin_spec_extract s33 e_v43 (by rw [he_v43]; rfl) h_v36 h_v40 h_v42 hinv33 h64 as ⟨v43, s34, hinv34, h_v43⟩ growing hG carrying h_v35 dropping h_v36 h_v40 h_v42 he_v43 hinv33 e_v43 s33 v36 v40 v42
      step as ⟨e_v44, he_v44⟩
      store_step with Store.builtin_spec_concat s34 e_v44 (by rw [he_v44]; rfl) h_v35 h_v43 hinv34 h64 as ⟨v44, s35, hinv35, h_v44⟩ growing hG carrying dropping h_v35 h_v43 he_v44 hinv34 e_v44 s34 v35 v43
      ite_done hinv35 hG with (eo_ite_false_rep _ hx_18 h_v44)
    · ite_branch hbv_18
      ite_stuck hinv9 hG with hx_18)
  store_step with h_ite_v45 as ⟨v45, s10, hinv10, h_v45⟩ growing hG carrying dropping h_ite_v45 h_v17 h_v2 h_v5 h_v8 hinv9 s9 v17 v2 v5 v8
  case_done hinv10 hG with h_v45 in EoCases.__run_evaluate.case_46 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option maxHeartbeats 18000000 in
/-- Case 46 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_46_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_46_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_46 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_46 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_46_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eupdate as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_update) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_46
  · simp only [ite_true]
    exact case_46_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_47_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_47_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_47 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_47_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_47
  store_step with CtorSpec.eo_bvnot.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_47
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_not s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_47 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 47 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_47_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_47_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_47 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_47_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvnot as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvnot) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_47
  · simp only [ite_true]
    exact case_47_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_48_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_48_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_48 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_48 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_48_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_48
  store_step with CtorSpec.eo_bvneg.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_48
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_neg s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_48 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 48 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_48_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_48_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_48 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_48 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_48_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvneg as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvneg) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_48
  · simp only [ite_true]
    exact case_48_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_49_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_49_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_49 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_49 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_49_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_49
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_49
  store_step with CtorSpec.eo_bvadd.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_49
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_49 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 49 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_49_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_49_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_49 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_49 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_49_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvadd as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvadd) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_49
  · simp only [ite_true]
    exact case_49_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_50_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_50_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_50 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_50 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_50_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_50
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_50
  store_step with CtorSpec.eo_bvmul.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_50
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_mul s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_50 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 50 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_50_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_50_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_50 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_50 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_50_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvmul as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvmul) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_50
  · simp only [ite_true]
    exact case_50_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_51_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_51_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_51 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_51 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_51_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_51
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_51
  store_step with CtorSpec.eo_bvudiv.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_51
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_eq s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  have h_ite_v36 := (show if_53_eo__24run_5fevaluate s5 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_53_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with ih.eo__24eo_5ftypeof s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 v10
      store_step with ih.eo__24bv_5fbitwidth s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24eo_5ftypeof s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v12 dropping
      store_step with ih.eo__24bv_5fbitwidth s8 v13 _ hinv8 h64 (hG.rem hrem) h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v13 v13
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_is_z s9 e_v15 (by rw [he_v15]; rfl) h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v14 he_v15 hinv9 e_v15 s9 v14
      have h_ite_v29 := (show if_52_eo__24run_5fevaluate s10 v15 v5 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_52_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s10
        rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
        · ite_branch hbv_16
          store_step with ih.eo__24eo_5ftypeof s10 v5 _ hinv10 h64 (hG.rem hrem) h_v5 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v15 v15
          store_step with ih.eo__24bv_5fbitwidth s11 v16 _ hinv11 h64 (hG.rem hrem) h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v16 v16
          step as ⟨e_v18, he_v18⟩
          store_step with Store.builtin_spec_is_neg s12 e_v18 (by rw [he_v18]; rfl) h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v17 he_v18 e_v18 v17
          have h_ite_v24 := (show if_51_eo__24run_5fevaluate s13 v18 v5 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_51_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s13
            rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
            · ite_branch hbv_19
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s13 0#u32 (0) (by rfl) hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v18 v18
              ite_done hinv14 hG with (eo_ite_true_rep _ hx_19 h_v19)
            · ite_branch hbv_19
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s13 2#u32 (2) (by rfl) hinv13 h64 as ⟨v20, s14, hinv14, h_v20⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v18 v18
              store_step with ih.eo__24eo_5ftypeof s14 v5 _ hinv14 h64 (hG.rem hrem) h_v5 as ⟨v21, s15, hinv15, h_v21⟩ growing hG carrying h_v2 h_v5 h_v12 h_v20 dropping
              store_step with ih.eo__24bv_5fbitwidth s15 v21 _ hinv15 h64 (hG.rem hrem) h_v21 as ⟨v22, s16, hinv16, h_v22⟩ growing hG carrying h_v2 h_v5 h_v12 h_v20 dropping h_v21 hinv15 s15 v21
              step as ⟨e_v23, he_v23⟩
              store_step with Store.builtin_spec_pow s16 e_v23 (by rw [he_v23]; rfl) h_v20 h_v22 hinv16 h64 as ⟨v23, s17, hinv17, h_v23⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v20 h_v22 he_v23 hinv16 e_v23 s16 v20 v22
              ite_done hinv17 hG with (eo_ite_false_rep _ hx_19 h_v23)
            · ite_branch hbv_19
              ite_stuck hinv13 hG with hx_19)
          store_step with h_ite_v24 as ⟨v24, s14, hinv14, h_v24⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_ite_v24 h_v18 v18
          ite_done hinv14 hG with (eo_ite_true_rep _ hx_16 h_v24)
        · ite_branch hbv_16
          store_step with CtorSpec.eo_int_2epow2.constant s10 hinv10 h64 as ⟨v25, s11, hinv11, h_v25⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v15 v15
          store_step with ih.eo__24eo_5ftypeof s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v26, s12, hinv12, h_v26⟩ growing hG carrying h_v2 h_v5 h_v12 h_v25 dropping
          store_step with ih.eo__24bv_5fbitwidth s12 v26 _ hinv12 h64 (hG.rem hrem) h_v26 as ⟨v27, s13, hinv13, h_v27⟩ growing hG carrying h_v2 h_v5 h_v12 h_v25 dropping h_v26 v26
          store_step with Store.apply_mk_rep s13 v25 v27 _ _ hinv13 h64 h_v25 h_v27 as ⟨v28, s14, hinv14, h_v28⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v25 h_v27 v25 v27
          ite_done hinv14 hG with (eo_ite_false_rep _ hx_16 h_v28)
        · ite_branch hbv_16
          ite_stuck hinv10 hG with hx_16)
      store_step with h_ite_v29 as ⟨v29, s11, hinv11, h_v29⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_ite_v29 h_v15 hinv10 s10 v15
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s11 1#u32 (-1) (by rfl) hinv11 h64 as ⟨v30, s12, hinv12, h_v30⟩ growing hG carrying h_v2 h_v5 h_v12 h_v29 dropping hinv11 s11
      step as ⟨e_v31, he_v31⟩
      store_step with Store.builtin_spec_add s12 e_v31 (by rw [he_v31]; rfl) h_v29 h_v30 hinv12 h64 as ⟨v31, s13, hinv13, h_v31⟩ growing hG carrying h_v2 h_v5 h_v12 dropping h_v29 h_v30 he_v31 hinv12 e_v31 s12 v29 v30
      step as ⟨e_v32, he_v32⟩
      store_step with Store.builtin_spec_to_bin s13 e_v32 (by rw [he_v32]; rfl) h_v12 h_v31 hinv13 h64 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v31 he_v32 hinv13 e_v32 s13 v12 v31
      ite_done hinv14 hG with (eo_ite_true_rep _ hx_11 h_v32)
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v33, s6, hinv6, h_v33⟩ growing hG carrying h_v2 dropping h_v10 h_v5 v10 v5
      store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v34, s7, hinv7, h_v34⟩ growing hG carrying h_v33 dropping h_v2 v2
      step as ⟨e_v35, he_v35⟩
      store_step with Store.builtin_spec_int_div s7 e_v35 (by rw [he_v35]; rfl) h_v33 h_v34 hinv7 h64 as ⟨v35, s8, hinv8, h_v35⟩ growing hG carrying dropping h_v33 h_v34 he_v35 hinv7 e_v35 s7 v33 v34
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_11 h_v35)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v36 as ⟨v36, s6, hinv6, h_v36⟩ growing hG carrying dropping h_ite_v36 h_v10 h_v2 h_v5 hinv5 s5 v10 v2 v5
  case_done hinv6 hG with h_v36 in EoCases.__run_evaluate.case_51 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 51 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_51_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_51_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_51 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_51 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_51_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvudiv as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvudiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_51
  · simp only [ite_true]
    exact case_51_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_52_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_52_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_52 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_52 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_52_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_52
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_52
  store_step with CtorSpec.eo_bvurem.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_52
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_eq s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  have h_ite_v15 := (show if_54_eo__24run_5fevaluate s5 v10 v5 v2 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_54_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 v10
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_11 h_v11)
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s5 v5 _ hinv5 h64 (hG.rem hrem) h_v5 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 dropping h_v10 h_v5 v10 v5
      store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v12 dropping h_v2 v2
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_int_mod s7 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv7 h64 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying dropping h_v12 h_v13 he_v14 hinv7 e_v14 s7 v12 v13
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_11 h_v14)
    · ite_branch hbv_11
      ite_stuck hinv5 hG with hx_11)
  store_step with h_ite_v15 as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v10 h_v2 h_v5 hinv5 s5 v10 v2 v5
  case_done hinv6 hG with h_v15 in EoCases.__run_evaluate.case_52 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 52 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_52_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_52_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_52 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_52 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_52_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvurem as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvurem) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_52
  · simp only [ite_true]
    exact case_52_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_53_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_53_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_53 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_53 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_53_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_53
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_53
  store_step with CtorSpec.eo_bvand.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_53
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_and s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_53 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 53 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_53_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_53_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_53 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_53 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_53_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvand as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvand) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_53
  · simp only [ite_true]
    exact case_53_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_54_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_54_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_54 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_54 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_54_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_54
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_54
  store_step with CtorSpec.eo_bvor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_54
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_or s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_54 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 54 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_54_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_54_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_54 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_54 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_54_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_54
  · simp only [ite_true]
    exact case_54_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_55_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_55_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_55 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_55_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_55
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_55
  store_step with CtorSpec.eo_bvxor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_55
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_xor s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_55 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 55 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_55_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_55_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_55 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_55_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvxor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvxor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_55
  · simp only [ite_true]
    exact case_55_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_56_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_56_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_56 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_56 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_56_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_56
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_56
  store_step with CtorSpec.eo_concat.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_56
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_concat s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__run_evaluate.case_56 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 56 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_56_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_56_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_56 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_56 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_56_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_concat as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_56
  · simp only [ite_true]
    exact case_56_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_57_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_57_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_57 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_57 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_57_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_57
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_57
  store_step with CtorSpec.eo_bvsub.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_57
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_add s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 he_v10 hinv4 e_v10 s4 v7 v9
  case_done hinv5 hG with h_v10 in EoCases.__run_evaluate.case_57 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 57 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_57_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_57_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_57 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_57 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_57_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsub as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsub) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_57
  · simp only [ite_true]
    exact case_57_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_58_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_58_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_58 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_58 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_58_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_58
  pat_destruct CtorSpec.eo_extract.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__run_evaluate.case_58
  obtain ⟨hn_v4, hn_v5⟩ := CtorSpec.eo_extract.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24run_5fevaluate s v2 _ hinv h64 hrem h_v2 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_extract s1 e_v7 (by rw [he_v7]; rfl) h_v6 h_v5 h_v4 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 he_v7 hinv1 e_v7 s1 v4 v5 v6
  case_done hinv2 hG with h_v7 in EoCases.__run_evaluate.case_58 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
theorem case_59_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_59_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_59 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_59 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_59_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_59
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_59
  store_step with CtorSpec.eo_bvult.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_59
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v2 h_v4 h_v6 hinv1 s1 v2 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_z s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_59 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 59 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_59_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_59_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_59 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_59 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_59_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvult) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_59
  · simp only [ite_true]
    exact case_59_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_60_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_60_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_60 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_60 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_60_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_60
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_60
  store_step with CtorSpec.eo_bvule.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_60
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_gt s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v9 dropping h_v5 hinv4 s4 v5
  store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v9 h_v10 dropping h_v2 hinv5 s5 v2
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_or s7 e_v13 (by rw [he_v13]; rfl) h_v9 h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v9 he_v13 hinv7 e_v13 s7 v12 v9
  case_done hinv8 hG with h_v13 in EoCases.__run_evaluate.case_60 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 60 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_60_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_60_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_60 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_60 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_60_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvule as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvule) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_60
  · simp only [ite_true]
    exact case_60_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_61_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_61_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_61 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_61 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_61_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_61
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_61
  store_step with CtorSpec.eo_bvugt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_61
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_z s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  case_done hinv6 hG with h_v11 in EoCases.__run_evaluate.case_61 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 61 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_61_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_61_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_61 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_61 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_61_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvugt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvugt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_61
  · simp only [ite_true]
    exact case_61_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_62_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_62_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_62 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_62 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_62_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_62
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_62
  store_step with CtorSpec.eo_bvuge.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_62
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_gt s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v9 dropping h_v5 hinv4 s4 v5
  store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v9 h_v10 dropping h_v2 hinv5 s5 v2
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_eq s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_or s7 e_v13 (by rw [he_v13]; rfl) h_v9 h_v12 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v9 he_v13 hinv7 e_v13 s7 v12 v9
  case_done hinv8 hG with h_v13 in EoCases.__run_evaluate.case_62 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 62 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_62_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_62_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_62 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_62 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_62_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvuge as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvuge) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_62
  · simp only [ite_true]
    exact case_62_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_63_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_63_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_63 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_63_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_63
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_63
  store_step with CtorSpec.eo_bvslt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_63
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24eo_5ftypeof s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 v13 _ hinv8 h64 (hG.rem hrem) h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v13 hinv8 s8 v13
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v14 hinv9 s9 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 h_v15 dropping hinv10 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_add s11 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v15 h_v16 he_v17 hinv11 e_v17 s11 v15 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_extract s12 e_v18 (by rw [he_v18]; rfl) h_v7 h_v12 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v17 h_v7 he_v18 hinv12 e_v18 s12 v12 v17 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s13 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v18 dropping hinv13 s13
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_eq s14 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
  have h_ite_v70 := (show if_58_eo__24run_5fevaluate s15 v20 v2 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_58_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s15
    rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      store_step with ih.eo__24eo_5ftypeof s16 v21 _ hinv16 h64 (hG.rem hrem) h_v21 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v21 v21
      store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v22 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s18 1#u32 (-1) (by rfl) hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_add s19 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 he_v25 e_v25 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_is_z s20 e_v26 (by rw [he_v26]; rfl) h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 he_v26 e_v26 v25
      have h_ite_v49 := (show if_56_eo__24run_5fevaluate s21 v26 v2 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_56_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s21
        rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
        · ite_branch hbv_27
          store_step with ih.eo__24run_5fevaluate s21 v2 _ hinv21 h64 (hG.rem hrem) h_v2 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24eo_5ftypeof s22 v27 _ hinv22 h64 (hG.rem hrem) h_v27 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
          store_step with ih.eo__24bv_5fbitwidth s23 v28 _ hinv23 h64 (hG.rem hrem) h_v28 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 dropping h_v28 v28
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s24 1#u32 (-1) (by rfl) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v29 dropping
          step as ⟨e_v31, he_v31⟩
          store_step with Store.builtin_spec_add s25 e_v31 (by rw [he_v31]; rfl) h_v29 h_v30 hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 dropping h_v29 h_v30 he_v31 e_v31 v29 v30
          step as ⟨e_v32, he_v32⟩
          store_step with Store.builtin_spec_is_neg s26 e_v32 (by rw [he_v32]; rfl) h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v31 he_v32 e_v32 v31
          have h_ite_v41 := (show if_55_eo__24run_5fevaluate s27 v32 v2 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_55_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s27
            rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              ite_done hinv28 hG with (eo_ite_true_rep _ hx_33 h_v33)
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 2#u32 (2) (by rfl) hinv27 h64 as ⟨v34, s28, hinv28, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              store_step with ih.eo__24run_5fevaluate s28 v2 _ hinv28 h64 (hG.rem hrem) h_v2 as ⟨v35, s29, hinv29, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping
              store_step with ih.eo__24eo_5ftypeof s29 v35 _ hinv29 h64 (hG.rem hrem) h_v35 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v35 v35
              store_step with ih.eo__24bv_5fbitwidth s30 v36 _ hinv30 h64 (hG.rem hrem) h_v36 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v36 v36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s31 1#u32 (-1) (by rfl) hinv31 h64 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v37 dropping
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_add s32 e_v39 (by rw [he_v39]; rfl) h_v37 h_v38 hinv32 h64 as ⟨v39, s33, hinv33, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v37 h_v38 he_v39 e_v39 v37 v38
              step as ⟨e_v40, he_v40⟩
              store_step with Store.builtin_spec_pow s33 e_v40 (by rw [he_v40]; rfl) h_v34 h_v39 hinv33 h64 as ⟨v40, s34, hinv34, h_v40⟩ growing hG carrying h_v2 h_v5 dropping h_v34 h_v39 he_v40 e_v40 v34 v39
              ite_done hinv34 hG with (eo_ite_false_rep _ hx_33 h_v40)
            · ite_branch hbv_33
              ite_stuck hinv27 hG with hx_33)
          store_step with h_ite_v41 as ⟨v41, s28, hinv28, h_v41⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v41 h_v32 v32
          ite_done hinv28 hG with (eo_ite_true_rep _ hx_27 h_v41)
        · ite_branch hbv_27
          store_step with CtorSpec.eo_int_2epow2.constant s21 hinv21 h64 as ⟨v42, s22, hinv22, h_v42⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v43, s23, hinv23, h_v43⟩ growing hG carrying h_v2 h_v5 h_v42 dropping
          store_step with ih.eo__24eo_5ftypeof s23 v43 _ hinv23 h64 (hG.rem hrem) h_v43 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v43 v43
          store_step with ih.eo__24bv_5fbitwidth s24 v44 _ hinv24 h64 (hG.rem hrem) h_v44 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v44 v44
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v46, s26, hinv26, h_v46⟩ growing hG carrying h_v2 h_v5 h_v42 h_v45 dropping
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_add s26 e_v47 (by rw [he_v47]; rfl) h_v45 h_v46 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v45 h_v46 he_v47 e_v47 v45 v46
          store_step with Store.apply_mk_rep s27 v42 v47 _ _ hinv27 h64 h_v42 h_v47 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v5 dropping h_v42 h_v47 v42 v47
          ite_done hinv28 hG with (eo_ite_false_rep _ hx_27 h_v48)
        · ite_branch hbv_27
          ite_stuck hinv21 hG with hx_27)
      store_step with h_ite_v49 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v49 h_v26 v26
      step as ⟨e_v50, he_v50⟩
      store_step with Store.builtin_spec_neg s22 e_v50 (by rw [he_v50]; rfl) h_v49 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_v2 h_v5 dropping h_v49 he_v50 e_v50 v49
      store_step with ih.eo__24run_5fevaluate s23 v2 _ hinv23 h64 (hG.rem hrem) h_v2 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v50 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 dropping
      store_step with ih.eo__24run_5fevaluate s25 v2 _ hinv25 h64 (hG.rem hrem) h_v2 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping
      store_step with ih.eo__24eo_5ftypeof s26 v53 _ hinv26 h64 (hG.rem hrem) h_v53 as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v53 v53
      store_step with ih.eo__24bv_5fbitwidth s27 v54 _ hinv27 h64 (hG.rem hrem) h_v54 as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v54 v54
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s28 2#u32 (-2) (by rfl) hinv28 h64 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 h_v55 dropping
      step as ⟨e_v57, he_v57⟩
      store_step with Store.builtin_spec_add s29 e_v57 (by rw [he_v57]; rfl) h_v55 h_v56 hinv29 h64 as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v55 h_v56 he_v57 e_v57 v55 v56
      step as ⟨e_v58, he_v58⟩
      store_step with Store.builtin_spec_extract s30 e_v58 (by rw [he_v58]; rfl) h_v51 h_v52 h_v57 hinv30 h64 as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v51 h_v52 h_v57 he_v58 e_v58 v51 v52 v57
      step as ⟨e_v59, he_v59⟩
      store_step with Store.builtin_spec_to_z s31 e_v59 (by rw [he_v59]; rfl) h_v58 hinv31 h64 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v58 he_v59 e_v59 v58
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_add s32 e_v60 (by rw [he_v60]; rfl) h_v50 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 dropping h_v50 h_v59 he_v60 e_v60 v50 v59
      ite_done hinv33 hG with (eo_ite_true_rep _ hx_21 h_v60)
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_v2 h_v5 h_v61 dropping
      store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_v5 h_v61 h_v62 dropping h_v2 v2
      store_step with ih.eo__24eo_5ftypeof s18 v63 _ hinv18 h64 (hG.rem hrem) h_v63 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_v5 h_v61 h_v62 dropping h_v63 v63
      store_step with ih.eo__24bv_5fbitwidth s19 v64 _ hinv19 h64 (hG.rem hrem) h_v64 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_v5 h_v61 h_v62 dropping h_v64 v64
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s20 2#u32 (-2) (by rfl) hinv20 h64 as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v5 h_v61 h_v62 h_v65 dropping
      step as ⟨e_v67, he_v67⟩
      store_step with Store.builtin_spec_add s21 e_v67 (by rw [he_v67]; rfl) h_v65 h_v66 hinv21 h64 as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v5 h_v61 h_v62 dropping h_v65 h_v66 he_v67 e_v67 v65 v66
      step as ⟨e_v68, he_v68⟩
      store_step with Store.builtin_spec_extract s22 e_v68 (by rw [he_v68]; rfl) h_v61 h_v62 h_v67 hinv22 h64 as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v5 dropping h_v61 h_v62 h_v67 he_v68 e_v68 v61 v62 v67
      step as ⟨e_v69, he_v69⟩
      store_step with Store.builtin_spec_to_z s23 e_v69 (by rw [he_v69]; rfl) h_v68 hinv23 h64 as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying h_v5 dropping h_v68 he_v69 e_v69 v68
      ite_done hinv24 hG with (eo_ite_false_rep _ hx_21 h_v69)
    · ite_branch hbv_21
      ite_stuck hinv15 hG with hx_21)
  store_step with h_ite_v70 as ⟨v70, s16, hinv16, h_v70⟩ growing hG carrying h_v5 dropping h_ite_v70 h_v2 h_v20 hinv15 s15 v2 v20
  store_step with ih.eo__24run_5fevaluate s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v71, s17, hinv17, h_v71⟩ growing hG carrying h_v5 h_v70 dropping hinv16 s16
  store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v72, s18, hinv18, h_v72⟩ growing hG carrying h_v5 h_v70 h_v71 dropping hinv17 s17
  store_step with ih.eo__24eo_5ftypeof s18 v72 _ hinv18 h64 (hG.rem hrem) h_v72 as ⟨v73, s19, hinv19, h_v73⟩ growing hG carrying h_v5 h_v70 h_v71 dropping h_v72 hinv18 s18 v72
  store_step with ih.eo__24bv_5fbitwidth s19 v73 _ hinv19 h64 (hG.rem hrem) h_v73 as ⟨v74, s20, hinv20, h_v74⟩ growing hG carrying h_v5 h_v70 h_v71 dropping h_v73 hinv19 s19 v73
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v75, s21, hinv21, h_v75⟩ growing hG carrying h_v5 h_v70 h_v71 h_v74 dropping hinv20 s20
  step as ⟨e_v76, he_v76⟩
  store_step with Store.builtin_spec_add s21 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv21 h64 as ⟨v76, s22, hinv22, h_v76⟩ growing hG carrying h_v5 h_v70 h_v71 dropping h_v74 h_v75 he_v76 hinv21 e_v76 s21 v74 v75
  store_step with ih.eo__24run_5fevaluate s22 v5 _ hinv22 h64 (hG.rem hrem) h_v5 as ⟨v77, s23, hinv23, h_v77⟩ growing hG carrying h_v5 h_v70 h_v71 h_v76 dropping hinv22 s22
  store_step with ih.eo__24eo_5ftypeof s23 v77 _ hinv23 h64 (hG.rem hrem) h_v77 as ⟨v78, s24, hinv24, h_v78⟩ growing hG carrying h_v5 h_v70 h_v71 h_v76 dropping h_v77 hinv23 s23 v77
  store_step with ih.eo__24bv_5fbitwidth s24 v78 _ hinv24 h64 (hG.rem hrem) h_v78 as ⟨v79, s25, hinv25, h_v79⟩ growing hG carrying h_v5 h_v70 h_v71 h_v76 dropping h_v78 hinv24 s24 v78
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v80, s26, hinv26, h_v80⟩ growing hG carrying h_v5 h_v70 h_v71 h_v76 h_v79 dropping hinv25 s25
  step as ⟨e_v81, he_v81⟩
  store_step with Store.builtin_spec_add s26 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv26 h64 as ⟨v81, s27, hinv27, h_v81⟩ growing hG carrying h_v5 h_v70 h_v71 h_v76 dropping h_v79 h_v80 he_v81 hinv26 e_v81 s26 v79 v80
  step as ⟨e_v82, he_v82⟩
  store_step with Store.builtin_spec_extract s27 e_v82 (by rw [he_v82]; rfl) h_v71 h_v76 h_v81 hinv27 h64 as ⟨v82, s28, hinv28, h_v82⟩ growing hG carrying h_v5 h_v70 dropping h_v71 h_v76 h_v81 he_v82 hinv27 e_v82 s27 v71 v76 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v83, s29, hinv29, h_v83⟩ growing hG carrying h_v5 h_v70 h_v82 dropping hinv28 s28
  step as ⟨e_v84, he_v84⟩
  store_step with Store.builtin_spec_eq s29 e_v84 (by rw [he_v84]; rfl) h_v82 h_v83 hinv29 h64 as ⟨v84, s30, hinv30, h_v84⟩ growing hG carrying h_v5 h_v70 dropping h_v82 h_v83 he_v84 hinv29 e_v84 s29 v82 v83
  have h_ite_v134 := (show if_62_eo__24run_5fevaluate s30 v84 v5 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_62_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s30
    rcases Store.boolean_value_term h_v84 with ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v85, s31, hinv31, h_v85⟩ growing hG carrying h_v5 h_v70 dropping h_v84 v84
      store_step with ih.eo__24eo_5ftypeof s31 v85 _ hinv31 h64 (hG.rem hrem) h_v85 as ⟨v86, s32, hinv32, h_v86⟩ growing hG carrying h_v5 h_v70 dropping h_v85 v85
      store_step with ih.eo__24bv_5fbitwidth s32 v86 _ hinv32 h64 (hG.rem hrem) h_v86 as ⟨v87, s33, hinv33, h_v87⟩ growing hG carrying h_v5 h_v70 dropping h_v86 v86
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s33 1#u32 (-1) (by rfl) hinv33 h64 as ⟨v88, s34, hinv34, h_v88⟩ growing hG carrying h_v5 h_v70 h_v87 dropping
      step as ⟨e_v89, he_v89⟩
      store_step with Store.builtin_spec_add s34 e_v89 (by rw [he_v89]; rfl) h_v87 h_v88 hinv34 h64 as ⟨v89, s35, hinv35, h_v89⟩ growing hG carrying h_v5 h_v70 dropping h_v87 h_v88 he_v89 e_v89 v87 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s35 e_v90 (by rw [he_v90]; rfl) h_v89 hinv35 h64 as ⟨v90, s36, hinv36, h_v90⟩ growing hG carrying h_v5 h_v70 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v113 := (show if_60_eo__24run_5fevaluate s36 v90 v5 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_60_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24run_5fevaluate s36 v5 _ hinv36 h64 (hG.rem hrem) h_v5 as ⟨v91, s37, hinv37, h_v91⟩ growing hG carrying h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24eo_5ftypeof s37 v91 _ hinv37 h64 (hG.rem hrem) h_v91 as ⟨v92, s38, hinv38, h_v92⟩ growing hG carrying h_v5 h_v70 dropping h_v91 v91
          store_step with ih.eo__24bv_5fbitwidth s38 v92 _ hinv38 h64 (hG.rem hrem) h_v92 as ⟨v93, s39, hinv39, h_v93⟩ growing hG carrying h_v5 h_v70 dropping h_v92 v92
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s39 1#u32 (-1) (by rfl) hinv39 h64 as ⟨v94, s40, hinv40, h_v94⟩ growing hG carrying h_v5 h_v70 h_v93 dropping
          step as ⟨e_v95, he_v95⟩
          store_step with Store.builtin_spec_add s40 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v5 h_v70 dropping h_v93 h_v94 he_v95 e_v95 v93 v94
          step as ⟨e_v96, he_v96⟩
          store_step with Store.builtin_spec_is_neg s41 e_v96 (by rw [he_v96]; rfl) h_v95 hinv41 h64 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v5 h_v70 dropping h_v95 he_v96 e_v96 v95
          have h_ite_v105 := (show if_59_eo__24run_5fevaluate s42 v96 v5 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_59_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by rfl) hinv42 h64 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v5 h_v70 dropping h_v96 v96
              ite_done hinv43 hG with (eo_ite_true_rep _ hx_97 h_v97)
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 2#u32 (2) (by rfl) hinv42 h64 as ⟨v98, s43, hinv43, h_v98⟩ growing hG carrying h_v5 h_v70 dropping h_v96 v96
              store_step with ih.eo__24run_5fevaluate s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v99, s44, hinv44, h_v99⟩ growing hG carrying h_v5 h_v70 h_v98 dropping
              store_step with ih.eo__24eo_5ftypeof s44 v99 _ hinv44 h64 (hG.rem hrem) h_v99 as ⟨v100, s45, hinv45, h_v100⟩ growing hG carrying h_v5 h_v70 h_v98 dropping h_v99 v99
              store_step with ih.eo__24bv_5fbitwidth s45 v100 _ hinv45 h64 (hG.rem hrem) h_v100 as ⟨v101, s46, hinv46, h_v101⟩ growing hG carrying h_v5 h_v70 h_v98 dropping h_v100 v100
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s46 1#u32 (-1) (by rfl) hinv46 h64 as ⟨v102, s47, hinv47, h_v102⟩ growing hG carrying h_v5 h_v70 h_v98 h_v101 dropping
              step as ⟨e_v103, he_v103⟩
              store_step with Store.builtin_spec_add s47 e_v103 (by rw [he_v103]; rfl) h_v101 h_v102 hinv47 h64 as ⟨v103, s48, hinv48, h_v103⟩ growing hG carrying h_v5 h_v70 h_v98 dropping h_v101 h_v102 he_v103 e_v103 v101 v102
              step as ⟨e_v104, he_v104⟩
              store_step with Store.builtin_spec_pow s48 e_v104 (by rw [he_v104]; rfl) h_v98 h_v103 hinv48 h64 as ⟨v104, s49, hinv49, h_v104⟩ growing hG carrying h_v5 h_v70 dropping h_v103 h_v98 he_v104 e_v104 v103 v98
              ite_done hinv49 hG with (eo_ite_false_rep _ hx_97 h_v104)
            · ite_branch hbv_97
              ite_stuck hinv42 hG with hx_97)
          store_step with h_ite_v105 as ⟨v105, s43, hinv43, h_v105⟩ growing hG carrying h_v5 h_v70 dropping h_ite_v105 h_v96 v96
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_91 h_v105)
        · ite_branch hbv_91
          store_step with CtorSpec.eo_int_2epow2.constant s36 hinv36 h64 as ⟨v106, s37, hinv37, h_v106⟩ growing hG carrying h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24run_5fevaluate s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v107, s38, hinv38, h_v107⟩ growing hG carrying h_v5 h_v70 h_v106 dropping
          store_step with ih.eo__24eo_5ftypeof s38 v107 _ hinv38 h64 (hG.rem hrem) h_v107 as ⟨v108, s39, hinv39, h_v108⟩ growing hG carrying h_v5 h_v70 h_v106 dropping h_v107 v107
          store_step with ih.eo__24bv_5fbitwidth s39 v108 _ hinv39 h64 (hG.rem hrem) h_v108 as ⟨v109, s40, hinv40, h_v109⟩ growing hG carrying h_v5 h_v70 h_v106 dropping h_v108 v108
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s40 1#u32 (-1) (by rfl) hinv40 h64 as ⟨v110, s41, hinv41, h_v110⟩ growing hG carrying h_v5 h_v70 h_v106 h_v109 dropping
          step as ⟨e_v111, he_v111⟩
          store_step with Store.builtin_spec_add s41 e_v111 (by rw [he_v111]; rfl) h_v109 h_v110 hinv41 h64 as ⟨v111, s42, hinv42, h_v111⟩ growing hG carrying h_v5 h_v70 h_v106 dropping h_v109 h_v110 he_v111 e_v111 v109 v110
          store_step with Store.apply_mk_rep s42 v106 v111 _ _ hinv42 h64 h_v106 h_v111 as ⟨v112, s43, hinv43, h_v112⟩ growing hG carrying h_v5 h_v70 dropping h_v106 h_v111 v106 v111
          ite_done hinv43 hG with (eo_ite_false_rep _ hx_91 h_v112)
        · ite_branch hbv_91
          ite_stuck hinv36 hG with hx_91)
      store_step with h_ite_v113 as ⟨v113, s37, hinv37, h_v113⟩ growing hG carrying h_v5 h_v70 dropping h_ite_v113 h_v90 v90
      step as ⟨e_v114, he_v114⟩
      store_step with Store.builtin_spec_neg s37 e_v114 (by rw [he_v114]; rfl) h_v113 hinv37 h64 as ⟨v114, s38, hinv38, h_v114⟩ growing hG carrying h_v5 h_v70 dropping h_v113 he_v114 e_v114 v113
      store_step with ih.eo__24run_5fevaluate s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v115, s39, hinv39, h_v115⟩ growing hG carrying h_v5 h_v70 h_v114 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s39 0#u32 (0) (by rfl) hinv39 h64 as ⟨v116, s40, hinv40, h_v116⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 dropping
      store_step with ih.eo__24run_5fevaluate s40 v5 _ hinv40 h64 (hG.rem hrem) h_v5 as ⟨v117, s41, hinv41, h_v117⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 h_v116 dropping hinv40 s40
      store_step with ih.eo__24eo_5ftypeof s41 v117 _ hinv41 h64 (hG.rem hrem) h_v117 as ⟨v118, s42, hinv42, h_v118⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v117 hinv41 s41 v117
      store_step with ih.eo__24bv_5fbitwidth s42 v118 _ hinv42 h64 (hG.rem hrem) h_v118 as ⟨v119, s43, hinv43, h_v119⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v118 hinv42 s42 v118
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s43 2#u32 (-2) (by rfl) hinv43 h64 as ⟨v120, s44, hinv44, h_v120⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 h_v116 h_v119 dropping hinv43 s43
      step as ⟨e_v121, he_v121⟩
      store_step with Store.builtin_spec_add s44 e_v121 (by rw [he_v121]; rfl) h_v119 h_v120 hinv44 h64 as ⟨v121, s45, hinv45, h_v121⟩ growing hG carrying h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v119 h_v120 he_v121 hinv44 e_v121 s44 v119 v120
      step as ⟨e_v122, he_v122⟩
      store_step with Store.builtin_spec_extract s45 e_v122 (by rw [he_v122]; rfl) h_v115 h_v116 h_v121 hinv45 h64 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_v5 h_v70 h_v114 dropping h_v115 h_v116 h_v121 he_v122 hinv45 e_v122 s45 v115 v116 v121
      step as ⟨e_v123, he_v123⟩
      store_step with Store.builtin_spec_to_z s46 e_v123 (by rw [he_v123]; rfl) h_v122 hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_v5 h_v70 h_v114 dropping h_v122 he_v123 hinv46 e_v123 s46 v122
      step as ⟨e_v124, he_v124⟩
      store_step with Store.builtin_spec_add s47 e_v124 (by rw [he_v124]; rfl) h_v114 h_v123 hinv47 h64 as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_v5 h_v70 dropping h_v114 h_v123 he_v124 hinv47 e_v124 s47 v114 v123
      ite_done hinv48 hG with (eo_ite_true_rep _ hx_85 h_v124)
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v125, s31, hinv31, h_v125⟩ growing hG carrying h_v5 h_v70 dropping h_v84 v84
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v126, s32, hinv32, h_v126⟩ growing hG carrying h_v5 h_v70 h_v125 dropping
      store_step with ih.eo__24run_5fevaluate s32 v5 _ hinv32 h64 (hG.rem hrem) h_v5 as ⟨v127, s33, hinv33, h_v127⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v5 v5
      store_step with ih.eo__24eo_5ftypeof s33 v127 _ hinv33 h64 (hG.rem hrem) h_v127 as ⟨v128, s34, hinv34, h_v128⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v127 hinv33 s33 v127
      store_step with ih.eo__24bv_5fbitwidth s34 v128 _ hinv34 h64 (hG.rem hrem) h_v128 as ⟨v129, s35, hinv35, h_v129⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v128 hinv34 s34 v128
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s35 2#u32 (-2) (by rfl) hinv35 h64 as ⟨v130, s36, hinv36, h_v130⟩ growing hG carrying h_v70 h_v125 h_v126 h_v129 dropping hinv35 s35
      step as ⟨e_v131, he_v131⟩
      store_step with Store.builtin_spec_add s36 e_v131 (by rw [he_v131]; rfl) h_v129 h_v130 hinv36 h64 as ⟨v131, s37, hinv37, h_v131⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v129 h_v130 he_v131 hinv36 e_v131 s36 v129 v130
      step as ⟨e_v132, he_v132⟩
      store_step with Store.builtin_spec_extract s37 e_v132 (by rw [he_v132]; rfl) h_v125 h_v126 h_v131 hinv37 h64 as ⟨v132, s38, hinv38, h_v132⟩ growing hG carrying h_v70 dropping h_v125 h_v126 h_v131 he_v132 hinv37 e_v132 s37 v125 v126 v131
      step as ⟨e_v133, he_v133⟩
      store_step with Store.builtin_spec_to_z s38 e_v133 (by rw [he_v133]; rfl) h_v132 hinv38 h64 as ⟨v133, s39, hinv39, h_v133⟩ growing hG carrying h_v70 dropping h_v132 he_v133 hinv38 e_v133 s38 v132
      ite_done hinv39 hG with (eo_ite_false_rep _ hx_85 h_v133)
    · ite_branch hbv_85
      ite_stuck hinv30 hG with hx_85)
  store_step with h_ite_v134 as ⟨v134, s31, hinv31, h_v134⟩ growing hG carrying h_v70 dropping h_ite_v134 h_v5 h_v84 hinv30 s30 v5 v84
  step as ⟨e_v135, he_v135⟩
  store_step with Store.builtin_spec_gt s31 e_v135 (by rw [he_v135]; rfl) h_v70 h_v134 hinv31 h64 as ⟨v135, s32, hinv32, h_v135⟩ growing hG carrying dropping h_v134 h_v70 he_v135 hinv31 e_v135 s31 v134 v70
  case_done hinv32 hG with h_v135 in EoCases.__run_evaluate.case_63 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 63 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_63_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_63_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_63 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_63_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvslt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvslt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_63
  · simp only [ite_true]
    exact case_63_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
/-- A statement of case 64 of `$run_evaluate`, proved on its own (`lift_pass`). -/
theorem case_64_eo__24run_5fevaluate_more_83 (n : Nat) (ih : Specs n) (s33 : Store) (v5 v136 v2 v135 : Term) {x_v5 x_v136 x_v2 x_v135 : Eo.Term}
    (hinv33 : s33.Inv) (h64 : Platform64) (hrem : s33.remaining ≤ n) (h_v5 : Represents.rep s33 v5 x_v5) (h_v136 : Represents.rep s33 v136 x_v136) (h_v2 : Represents.rep s33 v2 x_v2) (h_v135 : Represents.rep s33 v135 x_v135) (hn_v5 : x_v5 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    more_83_eo__24run_5fevaluate s33 v5 v136 v2 v135 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) => Represents.rep s' t (Eo.__eo_or x_v135 (Eo.__eo_eq (Eo.__eo_ite (Eo.__eo_eq (Eo.__eo_extract x_v136 (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1))) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.Term.Binary (1) (1))) (Eo.__eo_add (Eo.__eo_neg (Eo.__eo_ite (Eo.__eo_is_z (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.__eo_ite (Eo.__eo_is_neg (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.Term.Numeral (0)) (Eo.__eo_pow (Eo.Term.Numeral (2)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1))))) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.int_pow2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v5) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v5) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_ite (Eo.__eo_eq (Eo.__eo_extract (__run_evaluate x_v2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1))) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.Term.Binary (1) (1))) (Eo.__eo_add (Eo.__eo_neg (Eo.__eo_ite (Eo.__eo_is_z (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.__eo_ite (Eo.__eo_is_neg (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.Term.Numeral (0)) (Eo.__eo_pow (Eo.Term.Numeral (2)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1))))) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.int_pow2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v2) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v2) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-2))))))))
      | core.result.Result.Ok none => False
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_83_eo__24run_5fevaluate
  have hG := Store.Grows.refl s33
  store_step with ih.eo__24run_5fevaluate s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v137, s34, hinv34, h_v137⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping hinv33 s33
  store_step with ih.eo__24eo_5ftypeof s34 v137 _ hinv34 h64 (hG.rem hrem) h_v137 as ⟨v138, s35, hinv35, h_v138⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v137 hinv34 s34 v137
  store_step with ih.eo__24bv_5fbitwidth s35 v138 _ hinv35 h64 (hG.rem hrem) h_v138 as ⟨v139, s36, hinv36, h_v139⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v138 hinv35 s35 v138
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s36 1#u32 (-1) (by rfl) hinv36 h64 as ⟨v140, s37, hinv37, h_v140⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v139 dropping hinv36 s36
  step as ⟨e_v141, he_v141⟩
  store_step with Store.builtin_spec_add s37 e_v141 (by rw [he_v141]; rfl) h_v139 h_v140 hinv37 h64 as ⟨v141, s38, hinv38, h_v141⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v139 h_v140 he_v141 hinv37 e_v141 s37 v139 v140
  store_step with ih.eo__24run_5fevaluate s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v142, s39, hinv39, h_v142⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping hinv38 s38
  store_step with ih.eo__24eo_5ftypeof s39 v142 _ hinv39 h64 (hG.rem hrem) h_v142 as ⟨v143, s40, hinv40, h_v143⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v142 hinv39 s39 v142
  store_step with ih.eo__24bv_5fbitwidth s40 v143 _ hinv40 h64 (hG.rem hrem) h_v143 as ⟨v144, s41, hinv41, h_v144⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v143 hinv40 s40 v143
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s41 1#u32 (-1) (by rfl) hinv41 h64 as ⟨v145, s42, hinv42, h_v145⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 h_v144 dropping hinv41 s41
  step as ⟨e_v146, he_v146⟩
  store_step with Store.builtin_spec_add s42 e_v146 (by rw [he_v146]; rfl) h_v144 h_v145 hinv42 h64 as ⟨v146, s43, hinv43, h_v146⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v144 h_v145 he_v146 hinv42 e_v146 s42 v144 v145
  step as ⟨e_v147, he_v147⟩
  store_step with Store.builtin_spec_extract s43 e_v147 (by rw [he_v147]; rfl) h_v136 h_v141 h_v146 hinv43 h64 as ⟨v147, s44, hinv44, h_v147⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v136 h_v141 h_v146 he_v147 hinv43 e_v147 s43 v141 v146
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s44 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv44 h64 as ⟨v148, s45, hinv45, h_v148⟩ growing hG carrying h_v2 h_v5 h_v135 h_v147 dropping hinv44 s44
  step as ⟨e_v149, he_v149⟩
  store_step with Store.builtin_spec_eq s45 e_v149 (by rw [he_v149]; rfl) h_v147 h_v148 hinv45 h64 as ⟨v149, s46, hinv46, h_v149⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v147 h_v148 he_v149 hinv45 e_v149 s45 v147 v148
  have h_ite_v199 := (show if_76_eo__24run_5fevaluate s46 v149 v5 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_76_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s46
    rcases Store.boolean_value_term h_v149 with ⟨hx_150, hbv_150⟩ | ⟨hx_150, hbv_150⟩ | ⟨hx_150, hbv_150⟩
    · ite_branch hbv_150
      store_step with ih.eo__24run_5fevaluate s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v150, s47, hinv47, h_v150⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v149 v149
      store_step with ih.eo__24eo_5ftypeof s47 v150 _ hinv47 h64 (hG.rem hrem) h_v150 as ⟨v151, s48, hinv48, h_v151⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v150 v150
      store_step with ih.eo__24bv_5fbitwidth s48 v151 _ hinv48 h64 (hG.rem hrem) h_v151 as ⟨v152, s49, hinv49, h_v152⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v151 v151
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s49 1#u32 (-1) (by rfl) hinv49 h64 as ⟨v153, s50, hinv50, h_v153⟩ growing hG carrying h_v2 h_v5 h_v135 h_v152 dropping
      step as ⟨e_v154, he_v154⟩
      store_step with Store.builtin_spec_add s50 e_v154 (by rw [he_v154]; rfl) h_v152 h_v153 hinv50 h64 as ⟨v154, s51, hinv51, h_v154⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v152 h_v153 he_v154 e_v154 v152 v153
      step as ⟨e_v155, he_v155⟩
      store_step with Store.builtin_spec_is_z s51 e_v155 (by rw [he_v155]; rfl) h_v154 hinv51 h64 as ⟨v155, s52, hinv52, h_v155⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v154 he_v155 e_v155 v154
      have h_ite_v178 := (show if_74_eo__24run_5fevaluate s52 v155 v5 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_74_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s52
        rcases Store.boolean_value_term h_v155 with ⟨hx_156, hbv_156⟩ | ⟨hx_156, hbv_156⟩ | ⟨hx_156, hbv_156⟩
        · ite_branch hbv_156
          store_step with ih.eo__24run_5fevaluate s52 v5 _ hinv52 h64 (hG.rem hrem) h_v5 as ⟨v156, s53, hinv53, h_v156⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v155 v155
          store_step with ih.eo__24eo_5ftypeof s53 v156 _ hinv53 h64 (hG.rem hrem) h_v156 as ⟨v157, s54, hinv54, h_v157⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v156 v156
          store_step with ih.eo__24bv_5fbitwidth s54 v157 _ hinv54 h64 (hG.rem hrem) h_v157 as ⟨v158, s55, hinv55, h_v158⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v157 v157
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s55 1#u32 (-1) (by rfl) hinv55 h64 as ⟨v159, s56, hinv56, h_v159⟩ growing hG carrying h_v2 h_v5 h_v135 h_v158 dropping
          step as ⟨e_v160, he_v160⟩
          store_step with Store.builtin_spec_add s56 e_v160 (by rw [he_v160]; rfl) h_v158 h_v159 hinv56 h64 as ⟨v160, s57, hinv57, h_v160⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v158 h_v159 he_v160 e_v160 v158 v159
          step as ⟨e_v161, he_v161⟩
          store_step with Store.builtin_spec_is_neg s57 e_v161 (by rw [he_v161]; rfl) h_v160 hinv57 h64 as ⟨v161, s58, hinv58, h_v161⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v160 he_v161 e_v161 v160
          have h_ite_v170 := (show if_73_eo__24run_5fevaluate s58 v161 v5 ⦃ r s' => s'.Inv ∧ s58.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_73_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s58
            rcases Store.boolean_value_term h_v161 with ⟨hx_162, hbv_162⟩ | ⟨hx_162, hbv_162⟩ | ⟨hx_162, hbv_162⟩
            · ite_branch hbv_162
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by rfl) hinv58 h64 as ⟨v162, s59, hinv59, h_v162⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v161 v161
              ite_done hinv59 hG with (eo_ite_true_rep _ hx_162 h_v162)
            · ite_branch hbv_162
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s58 2#u32 (2) (by rfl) hinv58 h64 as ⟨v163, s59, hinv59, h_v163⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v161 v161
              store_step with ih.eo__24run_5fevaluate s59 v5 _ hinv59 h64 (hG.rem hrem) h_v5 as ⟨v164, s60, hinv60, h_v164⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping
              store_step with ih.eo__24eo_5ftypeof s60 v164 _ hinv60 h64 (hG.rem hrem) h_v164 as ⟨v165, s61, hinv61, h_v165⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v164 v164
              store_step with ih.eo__24bv_5fbitwidth s61 v165 _ hinv61 h64 (hG.rem hrem) h_v165 as ⟨v166, s62, hinv62, h_v166⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v165 v165
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s62 1#u32 (-1) (by rfl) hinv62 h64 as ⟨v167, s63, hinv63, h_v167⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 h_v166 dropping
              step as ⟨e_v168, he_v168⟩
              store_step with Store.builtin_spec_add s63 e_v168 (by rw [he_v168]; rfl) h_v166 h_v167 hinv63 h64 as ⟨v168, s64, hinv64, h_v168⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v166 h_v167 he_v168 e_v168 v166 v167
              step as ⟨e_v169, he_v169⟩
              store_step with Store.builtin_spec_pow s64 e_v169 (by rw [he_v169]; rfl) h_v163 h_v168 hinv64 h64 as ⟨v169, s65, hinv65, h_v169⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v163 h_v168 he_v169 e_v169 v163 v168
              ite_done hinv65 hG with (eo_ite_false_rep _ hx_162 h_v169)
            · ite_branch hbv_162
              ite_stuck hinv58 hG with hx_162)
          store_step with h_ite_v170 as ⟨v170, s59, hinv59, h_v170⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_ite_v170 h_v161 v161
          ite_done hinv59 hG with (eo_ite_true_rep _ hx_156 h_v170)
        · ite_branch hbv_156
          store_step with CtorSpec.eo_int_2epow2.constant s52 hinv52 h64 as ⟨v171, s53, hinv53, h_v171⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v155 v155
          store_step with ih.eo__24run_5fevaluate s53 v5 _ hinv53 h64 (hG.rem hrem) h_v5 as ⟨v172, s54, hinv54, h_v172⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping
          store_step with ih.eo__24eo_5ftypeof s54 v172 _ hinv54 h64 (hG.rem hrem) h_v172 as ⟨v173, s55, hinv55, h_v173⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v172 v172
          store_step with ih.eo__24bv_5fbitwidth s55 v173 _ hinv55 h64 (hG.rem hrem) h_v173 as ⟨v174, s56, hinv56, h_v174⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v173 v173
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s56 1#u32 (-1) (by rfl) hinv56 h64 as ⟨v175, s57, hinv57, h_v175⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 h_v174 dropping
          step as ⟨e_v176, he_v176⟩
          store_step with Store.builtin_spec_add s57 e_v176 (by rw [he_v176]; rfl) h_v174 h_v175 hinv57 h64 as ⟨v176, s58, hinv58, h_v176⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v174 h_v175 he_v176 e_v176 v174 v175
          store_step with Store.apply_mk_rep s58 v171 v176 _ _ hinv58 h64 h_v171 h_v176 as ⟨v177, s59, hinv59, h_v177⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v171 h_v176 v171 v176
          ite_done hinv59 hG with (eo_ite_false_rep _ hx_156 h_v177)
        · ite_branch hbv_156
          ite_stuck hinv52 hG with hx_156)
      store_step with h_ite_v178 as ⟨v178, s53, hinv53, h_v178⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_ite_v178 h_v155 v155
      step as ⟨e_v179, he_v179⟩
      store_step with Store.builtin_spec_neg s53 e_v179 (by rw [he_v179]; rfl) h_v178 hinv53 h64 as ⟨v179, s54, hinv54, h_v179⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v178 he_v179 e_v179 v178
      store_step with ih.eo__24run_5fevaluate s54 v5 _ hinv54 h64 (hG.rem hrem) h_v5 as ⟨v180, s55, hinv55, h_v180⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s55 0#u32 (0) (by rfl) hinv55 h64 as ⟨v181, s56, hinv56, h_v181⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 dropping
      store_step with ih.eo__24run_5fevaluate s56 v5 _ hinv56 h64 (hG.rem hrem) h_v5 as ⟨v182, s57, hinv57, h_v182⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping
      store_step with ih.eo__24eo_5ftypeof s57 v182 _ hinv57 h64 (hG.rem hrem) h_v182 as ⟨v183, s58, hinv58, h_v183⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v182 v182
      store_step with ih.eo__24bv_5fbitwidth s58 v183 _ hinv58 h64 (hG.rem hrem) h_v183 as ⟨v184, s59, hinv59, h_v184⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v183 v183
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s59 2#u32 (-2) (by rfl) hinv59 h64 as ⟨v185, s60, hinv60, h_v185⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 h_v184 dropping
      step as ⟨e_v186, he_v186⟩
      store_step with Store.builtin_spec_add s60 e_v186 (by rw [he_v186]; rfl) h_v184 h_v185 hinv60 h64 as ⟨v186, s61, hinv61, h_v186⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v184 h_v185 he_v186 e_v186 v184 v185
      step as ⟨e_v187, he_v187⟩
      store_step with Store.builtin_spec_extract s61 e_v187 (by rw [he_v187]; rfl) h_v180 h_v181 h_v186 hinv61 h64 as ⟨v187, s62, hinv62, h_v187⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping h_v180 h_v181 h_v186 he_v187 e_v187 v180 v181 v186
      step as ⟨e_v188, he_v188⟩
      store_step with Store.builtin_spec_to_z s62 e_v188 (by rw [he_v188]; rfl) h_v187 hinv62 h64 as ⟨v188, s63, hinv63, h_v188⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping h_v187 he_v188 e_v188 v187
      step as ⟨e_v189, he_v189⟩
      store_step with Store.builtin_spec_add s63 e_v189 (by rw [he_v189]; rfl) h_v179 h_v188 hinv63 h64 as ⟨v189, s64, hinv64, h_v189⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v179 h_v188 he_v189 e_v189 v179 v188
      ite_done hinv64 hG with (eo_ite_true_rep _ hx_150 h_v189)
    · ite_branch hbv_150
      store_step with ih.eo__24run_5fevaluate s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v190, s47, hinv47, h_v190⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v149 v149
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by rfl) hinv47 h64 as ⟨v191, s48, hinv48, h_v191⟩ growing hG carrying h_v2 h_v5 h_v135 h_v190 dropping
      store_step with ih.eo__24run_5fevaluate s48 v5 _ hinv48 h64 (hG.rem hrem) h_v5 as ⟨v192, s49, hinv49, h_v192⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v5 v5
      store_step with ih.eo__24eo_5ftypeof s49 v192 _ hinv49 h64 (hG.rem hrem) h_v192 as ⟨v193, s50, hinv50, h_v193⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v192 v192
      store_step with ih.eo__24bv_5fbitwidth s50 v193 _ hinv50 h64 (hG.rem hrem) h_v193 as ⟨v194, s51, hinv51, h_v194⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v193 v193
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s51 2#u32 (-2) (by rfl) hinv51 h64 as ⟨v195, s52, hinv52, h_v195⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 h_v194 dropping
      step as ⟨e_v196, he_v196⟩
      store_step with Store.builtin_spec_add s52 e_v196 (by rw [he_v196]; rfl) h_v194 h_v195 hinv52 h64 as ⟨v196, s53, hinv53, h_v196⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v194 h_v195 he_v196 e_v196 v194 v195
      step as ⟨e_v197, he_v197⟩
      store_step with Store.builtin_spec_extract s53 e_v197 (by rw [he_v197]; rfl) h_v190 h_v191 h_v196 hinv53 h64 as ⟨v197, s54, hinv54, h_v197⟩ growing hG carrying h_v2 h_v135 dropping h_v190 h_v191 h_v196 he_v197 e_v197 v190 v191 v196
      step as ⟨e_v198, he_v198⟩
      store_step with Store.builtin_spec_to_z s54 e_v198 (by rw [he_v198]; rfl) h_v197 hinv54 h64 as ⟨v198, s55, hinv55, h_v198⟩ growing hG carrying h_v2 h_v135 dropping h_v197 he_v198 e_v198 v197
      ite_done hinv55 hG with (eo_ite_false_rep _ hx_150 h_v198)
    · ite_branch hbv_150
      ite_stuck hinv46 hG with hx_150)
  store_step with h_ite_v199 as ⟨v199, s47, hinv47, h_v199⟩ growing hG carrying h_v2 h_v135 dropping h_ite_v199 h_v149 h_v5 hinv46 s46 v149 v5
  store_step with ih.eo__24run_5fevaluate s47 v2 _ hinv47 h64 (hG.rem hrem) h_v2 as ⟨v200, s48, hinv48, h_v200⟩ growing hG carrying h_v2 h_v135 h_v199 dropping hinv47 s47
  store_step with ih.eo__24run_5fevaluate s48 v2 _ hinv48 h64 (hG.rem hrem) h_v2 as ⟨v201, s49, hinv49, h_v201⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping hinv48 s48
  store_step with ih.eo__24eo_5ftypeof s49 v201 _ hinv49 h64 (hG.rem hrem) h_v201 as ⟨v202, s50, hinv50, h_v202⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v201 hinv49 s49 v201
  store_step with ih.eo__24bv_5fbitwidth s50 v202 _ hinv50 h64 (hG.rem hrem) h_v202 as ⟨v203, s51, hinv51, h_v203⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v202 hinv50 s50 v202
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s51 1#u32 (-1) (by rfl) hinv51 h64 as ⟨v204, s52, hinv52, h_v204⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v203 dropping hinv51 s51
  step as ⟨e_v205, he_v205⟩
  store_step with Store.builtin_spec_add s52 e_v205 (by rw [he_v205]; rfl) h_v203 h_v204 hinv52 h64 as ⟨v205, s53, hinv53, h_v205⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v203 h_v204 he_v205 hinv52 e_v205 s52 v203 v204
  store_step with ih.eo__24run_5fevaluate s53 v2 _ hinv53 h64 (hG.rem hrem) h_v2 as ⟨v206, s54, hinv54, h_v206⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping hinv53 s53
  store_step with ih.eo__24eo_5ftypeof s54 v206 _ hinv54 h64 (hG.rem hrem) h_v206 as ⟨v207, s55, hinv55, h_v207⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v206 hinv54 s54 v206
  store_step with ih.eo__24bv_5fbitwidth s55 v207 _ hinv55 h64 (hG.rem hrem) h_v207 as ⟨v208, s56, hinv56, h_v208⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v207 hinv55 s55 v207
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s56 1#u32 (-1) (by rfl) hinv56 h64 as ⟨v209, s57, hinv57, h_v209⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 h_v208 dropping hinv56 s56
  step as ⟨e_v210, he_v210⟩
  store_step with Store.builtin_spec_add s57 e_v210 (by rw [he_v210]; rfl) h_v208 h_v209 hinv57 h64 as ⟨v210, s58, hinv58, h_v210⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v208 h_v209 he_v210 hinv57 e_v210 s57 v208 v209
  step as ⟨e_v211, he_v211⟩
  store_step with Store.builtin_spec_extract s58 e_v211 (by rw [he_v211]; rfl) h_v200 h_v205 h_v210 hinv58 h64 as ⟨v211, s59, hinv59, h_v211⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v200 h_v205 h_v210 he_v211 hinv58 e_v211 s58 v200 v205 v210
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s59 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv59 h64 as ⟨v212, s60, hinv60, h_v212⟩ growing hG carrying h_v2 h_v135 h_v199 h_v211 dropping hinv59 s59
  step as ⟨e_v213, he_v213⟩
  store_step with Store.builtin_spec_eq s60 e_v213 (by rw [he_v213]; rfl) h_v211 h_v212 hinv60 h64 as ⟨v213, s61, hinv61, h_v213⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v211 h_v212 he_v213 hinv60 e_v213 s60 v211 v212
  have h_ite_v263 := (show if_80_eo__24run_5fevaluate s61 v213 v2 ⦃ r s' => s'.Inv ∧ s61.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_80_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s61
    rcases Store.boolean_value_term h_v213 with ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩
    · ite_branch hbv_214
      store_step with ih.eo__24run_5fevaluate s61 v2 _ hinv61 h64 (hG.rem hrem) h_v2 as ⟨v214, s62, hinv62, h_v214⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v213 v213
      store_step with ih.eo__24eo_5ftypeof s62 v214 _ hinv62 h64 (hG.rem hrem) h_v214 as ⟨v215, s63, hinv63, h_v215⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v214 v214
      store_step with ih.eo__24bv_5fbitwidth s63 v215 _ hinv63 h64 (hG.rem hrem) h_v215 as ⟨v216, s64, hinv64, h_v216⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v215 v215
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s64 1#u32 (-1) (by rfl) hinv64 h64 as ⟨v217, s65, hinv65, h_v217⟩ growing hG carrying h_v2 h_v135 h_v199 h_v216 dropping
      step as ⟨e_v218, he_v218⟩
      store_step with Store.builtin_spec_add s65 e_v218 (by rw [he_v218]; rfl) h_v216 h_v217 hinv65 h64 as ⟨v218, s66, hinv66, h_v218⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v216 h_v217 he_v218 e_v218 v216 v217
      step as ⟨e_v219, he_v219⟩
      store_step with Store.builtin_spec_is_z s66 e_v219 (by rw [he_v219]; rfl) h_v218 hinv66 h64 as ⟨v219, s67, hinv67, h_v219⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v218 he_v219 e_v219 v218
      have h_ite_v242 := (show if_78_eo__24run_5fevaluate s67 v219 v2 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_78_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s67
        rcases Store.boolean_value_term h_v219 with ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩
        · ite_branch hbv_220
          store_step with ih.eo__24run_5fevaluate s67 v2 _ hinv67 h64 (hG.rem hrem) h_v2 as ⟨v220, s68, hinv68, h_v220⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v219 v219
          store_step with ih.eo__24eo_5ftypeof s68 v220 _ hinv68 h64 (hG.rem hrem) h_v220 as ⟨v221, s69, hinv69, h_v221⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v220 v220
          store_step with ih.eo__24bv_5fbitwidth s69 v221 _ hinv69 h64 (hG.rem hrem) h_v221 as ⟨v222, s70, hinv70, h_v222⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v221 v221
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s70 1#u32 (-1) (by rfl) hinv70 h64 as ⟨v223, s71, hinv71, h_v223⟩ growing hG carrying h_v2 h_v135 h_v199 h_v222 dropping
          step as ⟨e_v224, he_v224⟩
          store_step with Store.builtin_spec_add s71 e_v224 (by rw [he_v224]; rfl) h_v222 h_v223 hinv71 h64 as ⟨v224, s72, hinv72, h_v224⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v222 h_v223 he_v224 e_v224 v222 v223
          step as ⟨e_v225, he_v225⟩
          store_step with Store.builtin_spec_is_neg s72 e_v225 (by rw [he_v225]; rfl) h_v224 hinv72 h64 as ⟨v225, s73, hinv73, h_v225⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v224 he_v225 e_v225 v224
          have h_ite_v234 := (show if_77_eo__24run_5fevaluate s73 v225 v2 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_77_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s73
            rcases Store.boolean_value_term h_v225 with ⟨hx_226, hbv_226⟩ | ⟨hx_226, hbv_226⟩ | ⟨hx_226, hbv_226⟩
            · ite_branch hbv_226
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by rfl) hinv73 h64 as ⟨v226, s74, hinv74, h_v226⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v225 v225
              ite_done hinv74 hG with (eo_ite_true_rep _ hx_226 h_v226)
            · ite_branch hbv_226
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s73 2#u32 (2) (by rfl) hinv73 h64 as ⟨v227, s74, hinv74, h_v227⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v225 v225
              store_step with ih.eo__24run_5fevaluate s74 v2 _ hinv74 h64 (hG.rem hrem) h_v2 as ⟨v228, s75, hinv75, h_v228⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping
              store_step with ih.eo__24eo_5ftypeof s75 v228 _ hinv75 h64 (hG.rem hrem) h_v228 as ⟨v229, s76, hinv76, h_v229⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v228 v228
              store_step with ih.eo__24bv_5fbitwidth s76 v229 _ hinv76 h64 (hG.rem hrem) h_v229 as ⟨v230, s77, hinv77, h_v230⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v229 v229
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s77 1#u32 (-1) (by rfl) hinv77 h64 as ⟨v231, s78, hinv78, h_v231⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 h_v230 dropping
              step as ⟨e_v232, he_v232⟩
              store_step with Store.builtin_spec_add s78 e_v232 (by rw [he_v232]; rfl) h_v230 h_v231 hinv78 h64 as ⟨v232, s79, hinv79, h_v232⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v230 h_v231 he_v232 e_v232 v230 v231
              step as ⟨e_v233, he_v233⟩
              store_step with Store.builtin_spec_pow s79 e_v233 (by rw [he_v233]; rfl) h_v227 h_v232 hinv79 h64 as ⟨v233, s80, hinv80, h_v233⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v227 h_v232 he_v233 e_v233 v227 v232
              ite_done hinv80 hG with (eo_ite_false_rep _ hx_226 h_v233)
            · ite_branch hbv_226
              ite_stuck hinv73 hG with hx_226)
          store_step with h_ite_v234 as ⟨v234, s74, hinv74, h_v234⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_ite_v234 h_v225 v225
          ite_done hinv74 hG with (eo_ite_true_rep _ hx_220 h_v234)
        · ite_branch hbv_220
          store_step with CtorSpec.eo_int_2epow2.constant s67 hinv67 h64 as ⟨v235, s68, hinv68, h_v235⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v219 v219
          store_step with ih.eo__24run_5fevaluate s68 v2 _ hinv68 h64 (hG.rem hrem) h_v2 as ⟨v236, s69, hinv69, h_v236⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping
          store_step with ih.eo__24eo_5ftypeof s69 v236 _ hinv69 h64 (hG.rem hrem) h_v236 as ⟨v237, s70, hinv70, h_v237⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v236 v236
          store_step with ih.eo__24bv_5fbitwidth s70 v237 _ hinv70 h64 (hG.rem hrem) h_v237 as ⟨v238, s71, hinv71, h_v238⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v237 v237
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s71 1#u32 (-1) (by rfl) hinv71 h64 as ⟨v239, s72, hinv72, h_v239⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 h_v238 dropping
          step as ⟨e_v240, he_v240⟩
          store_step with Store.builtin_spec_add s72 e_v240 (by rw [he_v240]; rfl) h_v238 h_v239 hinv72 h64 as ⟨v240, s73, hinv73, h_v240⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v238 h_v239 he_v240 e_v240 v238 v239
          store_step with Store.apply_mk_rep s73 v235 v240 _ _ hinv73 h64 h_v235 h_v240 as ⟨v241, s74, hinv74, h_v241⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v235 h_v240 v235 v240
          ite_done hinv74 hG with (eo_ite_false_rep _ hx_220 h_v241)
        · ite_branch hbv_220
          ite_stuck hinv67 hG with hx_220)
      store_step with h_ite_v242 as ⟨v242, s68, hinv68, h_v242⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_ite_v242 h_v219 v219
      step as ⟨e_v243, he_v243⟩
      store_step with Store.builtin_spec_neg s68 e_v243 (by rw [he_v243]; rfl) h_v242 hinv68 h64 as ⟨v243, s69, hinv69, h_v243⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v242 he_v243 e_v243 v242
      store_step with ih.eo__24run_5fevaluate s69 v2 _ hinv69 h64 (hG.rem hrem) h_v2 as ⟨v244, s70, hinv70, h_v244⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by rfl) hinv70 h64 as ⟨v245, s71, hinv71, h_v245⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 dropping
      store_step with ih.eo__24run_5fevaluate s71 v2 _ hinv71 h64 (hG.rem hrem) h_v2 as ⟨v246, s72, hinv72, h_v246⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping hinv71 s71
      store_step with ih.eo__24eo_5ftypeof s72 v246 _ hinv72 h64 (hG.rem hrem) h_v246 as ⟨v247, s73, hinv73, h_v247⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v246 hinv72 s72 v246
      store_step with ih.eo__24bv_5fbitwidth s73 v247 _ hinv73 h64 (hG.rem hrem) h_v247 as ⟨v248, s74, hinv74, h_v248⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v247 hinv73 s73 v247
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s74 2#u32 (-2) (by rfl) hinv74 h64 as ⟨v249, s75, hinv75, h_v249⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 h_v248 dropping hinv74 s74
      step as ⟨e_v250, he_v250⟩
      store_step with Store.builtin_spec_add s75 e_v250 (by rw [he_v250]; rfl) h_v248 h_v249 hinv75 h64 as ⟨v250, s76, hinv76, h_v250⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v248 h_v249 he_v250 hinv75 e_v250 s75 v248 v249
      step as ⟨e_v251, he_v251⟩
      store_step with Store.builtin_spec_extract s76 e_v251 (by rw [he_v251]; rfl) h_v244 h_v245 h_v250 hinv76 h64 as ⟨v251, s77, hinv77, h_v251⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping h_v244 h_v245 h_v250 he_v251 hinv76 e_v251 s76 v244 v245 v250
      step as ⟨e_v252, he_v252⟩
      store_step with Store.builtin_spec_to_z s77 e_v252 (by rw [he_v252]; rfl) h_v251 hinv77 h64 as ⟨v252, s78, hinv78, h_v252⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping h_v251 he_v252 hinv77 e_v252 s77 v251
      step as ⟨e_v253, he_v253⟩
      store_step with Store.builtin_spec_add s78 e_v253 (by rw [he_v253]; rfl) h_v243 h_v252 hinv78 h64 as ⟨v253, s79, hinv79, h_v253⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v243 h_v252 he_v253 hinv78 e_v253 s78 v243 v252
      ite_done hinv79 hG with (eo_ite_true_rep _ hx_214 h_v253)
    · ite_branch hbv_214
      store_step with ih.eo__24run_5fevaluate s61 v2 _ hinv61 h64 (hG.rem hrem) h_v2 as ⟨v254, s62, hinv62, h_v254⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v213 v213
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s62 0#u32 (0) (by rfl) hinv62 h64 as ⟨v255, s63, hinv63, h_v255⟩ growing hG carrying h_v2 h_v135 h_v199 h_v254 dropping
      store_step with ih.eo__24run_5fevaluate s63 v2 _ hinv63 h64 (hG.rem hrem) h_v2 as ⟨v256, s64, hinv64, h_v256⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v2 v2
      store_step with ih.eo__24eo_5ftypeof s64 v256 _ hinv64 h64 (hG.rem hrem) h_v256 as ⟨v257, s65, hinv65, h_v257⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v256 v256
      store_step with ih.eo__24bv_5fbitwidth s65 v257 _ hinv65 h64 (hG.rem hrem) h_v257 as ⟨v258, s66, hinv66, h_v258⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v257 hinv65 s65 v257
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s66 2#u32 (-2) (by rfl) hinv66 h64 as ⟨v259, s67, hinv67, h_v259⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 h_v258 dropping hinv66 s66
      step as ⟨e_v260, he_v260⟩
      store_step with Store.builtin_spec_add s67 e_v260 (by rw [he_v260]; rfl) h_v258 h_v259 hinv67 h64 as ⟨v260, s68, hinv68, h_v260⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v258 h_v259 he_v260 hinv67 e_v260 s67 v258 v259
      step as ⟨e_v261, he_v261⟩
      store_step with Store.builtin_spec_extract s68 e_v261 (by rw [he_v261]; rfl) h_v254 h_v255 h_v260 hinv68 h64 as ⟨v261, s69, hinv69, h_v261⟩ growing hG carrying h_v135 h_v199 dropping h_v254 h_v255 h_v260 he_v261 hinv68 e_v261 s68 v254 v255 v260
      step as ⟨e_v262, he_v262⟩
      store_step with Store.builtin_spec_to_z s69 e_v262 (by rw [he_v262]; rfl) h_v261 hinv69 h64 as ⟨v262, s70, hinv70, h_v262⟩ growing hG carrying h_v135 h_v199 dropping h_v261 he_v262 hinv69 e_v262 s69 v261
      ite_done hinv70 hG with (eo_ite_false_rep _ hx_214 h_v262)
    · ite_branch hbv_214
      ite_stuck hinv61 hG with hx_214)
  store_step with h_ite_v263 as ⟨v263, s62, hinv62, h_v263⟩ growing hG carrying h_v135 h_v199 dropping h_ite_v263 h_v2 h_v213 hinv61 s61 v2 v213
  step as ⟨e_v264, he_v264⟩
  store_step with Store.builtin_spec_eq s62 e_v264 (by rw [he_v264]; rfl) h_v199 h_v263 hinv62 h64 as ⟨v264, s63, hinv63, h_v264⟩ growing hG carrying h_v135 dropping h_v199 h_v263 he_v264 hinv62 e_v264 s62 v199 v263
  step as ⟨e_v265, he_v265⟩
  store_step with Store.builtin_spec_or s63 e_v265 (by rw [he_v265]; rfl) h_v135 h_v264 hinv63 h64 as ⟨v265, s64, hinv64, h_v265⟩ growing hG carrying dropping h_v135 h_v264 he_v265 hinv63 e_v265 s63 v264
  tail_done hinv64 hG with h_v265

set_option maxHeartbeats 18000000 in
theorem case_64_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_64_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_64 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_64 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_64_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_64
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_64
  store_step with CtorSpec.eo_bvsle.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_64
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24eo_5ftypeof s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 v13 _ hinv8 h64 (hG.rem hrem) h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v13 hinv8 s8 v13
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v14 hinv9 s9 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 h_v15 dropping hinv10 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_add s11 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v15 h_v16 he_v17 hinv11 e_v17 s11 v15 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_extract s12 e_v18 (by rw [he_v18]; rfl) h_v7 h_v12 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v17 h_v7 he_v18 hinv12 e_v18 s12 v12 v17 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s13 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v18 dropping hinv13 s13
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_eq s14 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
  have h_ite_v70 := (show if_68_eo__24run_5fevaluate s15 v20 v2 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_68_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s15
    rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      store_step with ih.eo__24eo_5ftypeof s16 v21 _ hinv16 h64 (hG.rem hrem) h_v21 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v21 v21
      store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v22 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s18 1#u32 (-1) (by rfl) hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_add s19 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 he_v25 e_v25 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_is_z s20 e_v26 (by rw [he_v26]; rfl) h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 he_v26 e_v26 v25
      have h_ite_v49 := (show if_66_eo__24run_5fevaluate s21 v26 v2 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_66_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s21
        rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
        · ite_branch hbv_27
          store_step with ih.eo__24run_5fevaluate s21 v2 _ hinv21 h64 (hG.rem hrem) h_v2 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24eo_5ftypeof s22 v27 _ hinv22 h64 (hG.rem hrem) h_v27 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
          store_step with ih.eo__24bv_5fbitwidth s23 v28 _ hinv23 h64 (hG.rem hrem) h_v28 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 dropping h_v28 v28
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s24 1#u32 (-1) (by rfl) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v29 dropping
          step as ⟨e_v31, he_v31⟩
          store_step with Store.builtin_spec_add s25 e_v31 (by rw [he_v31]; rfl) h_v29 h_v30 hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 dropping h_v29 h_v30 he_v31 e_v31 v29 v30
          step as ⟨e_v32, he_v32⟩
          store_step with Store.builtin_spec_is_neg s26 e_v32 (by rw [he_v32]; rfl) h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v31 he_v32 e_v32 v31
          have h_ite_v41 := (show if_65_eo__24run_5fevaluate s27 v32 v2 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_65_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s27
            rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              ite_done hinv28 hG with (eo_ite_true_rep _ hx_33 h_v33)
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 2#u32 (2) (by rfl) hinv27 h64 as ⟨v34, s28, hinv28, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              store_step with ih.eo__24run_5fevaluate s28 v2 _ hinv28 h64 (hG.rem hrem) h_v2 as ⟨v35, s29, hinv29, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping
              store_step with ih.eo__24eo_5ftypeof s29 v35 _ hinv29 h64 (hG.rem hrem) h_v35 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v35 v35
              store_step with ih.eo__24bv_5fbitwidth s30 v36 _ hinv30 h64 (hG.rem hrem) h_v36 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v36 v36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s31 1#u32 (-1) (by rfl) hinv31 h64 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v37 dropping
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_add s32 e_v39 (by rw [he_v39]; rfl) h_v37 h_v38 hinv32 h64 as ⟨v39, s33, hinv33, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v37 h_v38 he_v39 e_v39 v37 v38
              step as ⟨e_v40, he_v40⟩
              store_step with Store.builtin_spec_pow s33 e_v40 (by rw [he_v40]; rfl) h_v34 h_v39 hinv33 h64 as ⟨v40, s34, hinv34, h_v40⟩ growing hG carrying h_v2 h_v5 dropping h_v34 h_v39 he_v40 e_v40 v34 v39
              ite_done hinv34 hG with (eo_ite_false_rep _ hx_33 h_v40)
            · ite_branch hbv_33
              ite_stuck hinv27 hG with hx_33)
          store_step with h_ite_v41 as ⟨v41, s28, hinv28, h_v41⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v41 h_v32 v32
          ite_done hinv28 hG with (eo_ite_true_rep _ hx_27 h_v41)
        · ite_branch hbv_27
          store_step with CtorSpec.eo_int_2epow2.constant s21 hinv21 h64 as ⟨v42, s22, hinv22, h_v42⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v43, s23, hinv23, h_v43⟩ growing hG carrying h_v2 h_v5 h_v42 dropping
          store_step with ih.eo__24eo_5ftypeof s23 v43 _ hinv23 h64 (hG.rem hrem) h_v43 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v43 v43
          store_step with ih.eo__24bv_5fbitwidth s24 v44 _ hinv24 h64 (hG.rem hrem) h_v44 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v44 v44
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v46, s26, hinv26, h_v46⟩ growing hG carrying h_v2 h_v5 h_v42 h_v45 dropping
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_add s26 e_v47 (by rw [he_v47]; rfl) h_v45 h_v46 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v45 h_v46 he_v47 e_v47 v45 v46
          store_step with Store.apply_mk_rep s27 v42 v47 _ _ hinv27 h64 h_v42 h_v47 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v5 dropping h_v42 h_v47 v42 v47
          ite_done hinv28 hG with (eo_ite_false_rep _ hx_27 h_v48)
        · ite_branch hbv_27
          ite_stuck hinv21 hG with hx_27)
      store_step with h_ite_v49 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v49 h_v26 v26
      step as ⟨e_v50, he_v50⟩
      store_step with Store.builtin_spec_neg s22 e_v50 (by rw [he_v50]; rfl) h_v49 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_v2 h_v5 dropping h_v49 he_v50 e_v50 v49
      store_step with ih.eo__24run_5fevaluate s23 v2 _ hinv23 h64 (hG.rem hrem) h_v2 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v50 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 dropping
      store_step with ih.eo__24run_5fevaluate s25 v2 _ hinv25 h64 (hG.rem hrem) h_v2 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping
      store_step with ih.eo__24eo_5ftypeof s26 v53 _ hinv26 h64 (hG.rem hrem) h_v53 as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v53 v53
      store_step with ih.eo__24bv_5fbitwidth s27 v54 _ hinv27 h64 (hG.rem hrem) h_v54 as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v54 v54
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s28 2#u32 (-2) (by rfl) hinv28 h64 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 h_v55 dropping
      step as ⟨e_v57, he_v57⟩
      store_step with Store.builtin_spec_add s29 e_v57 (by rw [he_v57]; rfl) h_v55 h_v56 hinv29 h64 as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v55 h_v56 he_v57 e_v57 v55 v56
      step as ⟨e_v58, he_v58⟩
      store_step with Store.builtin_spec_extract s30 e_v58 (by rw [he_v58]; rfl) h_v51 h_v52 h_v57 hinv30 h64 as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v51 h_v52 h_v57 he_v58 e_v58 v51 v52 v57
      step as ⟨e_v59, he_v59⟩
      store_step with Store.builtin_spec_to_z s31 e_v59 (by rw [he_v59]; rfl) h_v58 hinv31 h64 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v58 he_v59 e_v59 v58
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_add s32 e_v60 (by rw [he_v60]; rfl) h_v50 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 dropping h_v50 h_v59 he_v60 e_v60 v50 v59
      ite_done hinv33 hG with (eo_ite_true_rep _ hx_21 h_v60)
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v2 _ hinv15 h64 (hG.rem hrem) h_v2 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_v2 h_v5 h_v61 dropping
      store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping
      store_step with ih.eo__24eo_5ftypeof s18 v63 _ hinv18 h64 (hG.rem hrem) h_v63 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v63 v63
      store_step with ih.eo__24bv_5fbitwidth s19 v64 _ hinv19 h64 (hG.rem hrem) h_v64 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v64 v64
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s20 2#u32 (-2) (by rfl) hinv20 h64 as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 h_v65 dropping
      step as ⟨e_v67, he_v67⟩
      store_step with Store.builtin_spec_add s21 e_v67 (by rw [he_v67]; rfl) h_v65 h_v66 hinv21 h64 as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v65 h_v66 he_v67 e_v67 v65 v66
      step as ⟨e_v68, he_v68⟩
      store_step with Store.builtin_spec_extract s22 e_v68 (by rw [he_v68]; rfl) h_v61 h_v62 h_v67 hinv22 h64 as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v2 h_v5 dropping h_v61 h_v62 h_v67 he_v68 e_v68 v61 v62 v67
      step as ⟨e_v69, he_v69⟩
      store_step with Store.builtin_spec_to_z s23 e_v69 (by rw [he_v69]; rfl) h_v68 hinv23 h64 as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying h_v2 h_v5 dropping h_v68 he_v69 e_v69 v68
      ite_done hinv24 hG with (eo_ite_false_rep _ hx_21 h_v69)
    · ite_branch hbv_21
      ite_stuck hinv15 hG with hx_21)
  store_step with h_ite_v70 as ⟨v70, s16, hinv16, h_v70⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v70 h_v20 hinv15 s15 v20
  store_step with ih.eo__24run_5fevaluate s16 v5 _ hinv16 h64 (hG.rem hrem) h_v5 as ⟨v71, s17, hinv17, h_v71⟩ growing hG carrying h_v2 h_v5 h_v70 dropping hinv16 s16
  store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v72, s18, hinv18, h_v72⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping hinv17 s17
  store_step with ih.eo__24eo_5ftypeof s18 v72 _ hinv18 h64 (hG.rem hrem) h_v72 as ⟨v73, s19, hinv19, h_v73⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v72 hinv18 s18 v72
  store_step with ih.eo__24bv_5fbitwidth s19 v73 _ hinv19 h64 (hG.rem hrem) h_v73 as ⟨v74, s20, hinv20, h_v74⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v73 hinv19 s19 v73
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v75, s21, hinv21, h_v75⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v74 dropping hinv20 s20
  step as ⟨e_v76, he_v76⟩
  store_step with Store.builtin_spec_add s21 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv21 h64 as ⟨v76, s22, hinv22, h_v76⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v74 h_v75 he_v76 hinv21 e_v76 s21 v74 v75
  store_step with ih.eo__24run_5fevaluate s22 v5 _ hinv22 h64 (hG.rem hrem) h_v5 as ⟨v77, s23, hinv23, h_v77⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping hinv22 s22
  store_step with ih.eo__24eo_5ftypeof s23 v77 _ hinv23 h64 (hG.rem hrem) h_v77 as ⟨v78, s24, hinv24, h_v78⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v77 hinv23 s23 v77
  store_step with ih.eo__24bv_5fbitwidth s24 v78 _ hinv24 h64 (hG.rem hrem) h_v78 as ⟨v79, s25, hinv25, h_v79⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v78 hinv24 s24 v78
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v80, s26, hinv26, h_v80⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 h_v79 dropping hinv25 s25
  step as ⟨e_v81, he_v81⟩
  store_step with Store.builtin_spec_add s26 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv26 h64 as ⟨v81, s27, hinv27, h_v81⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v79 h_v80 he_v81 hinv26 e_v81 s26 v79 v80
  step as ⟨e_v82, he_v82⟩
  store_step with Store.builtin_spec_extract s27 e_v82 (by rw [he_v82]; rfl) h_v71 h_v76 h_v81 hinv27 h64 as ⟨v82, s28, hinv28, h_v82⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v71 h_v76 h_v81 he_v82 hinv27 e_v82 s27 v71 v76 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v83, s29, hinv29, h_v83⟩ growing hG carrying h_v2 h_v5 h_v70 h_v82 dropping hinv28 s28
  step as ⟨e_v84, he_v84⟩
  store_step with Store.builtin_spec_eq s29 e_v84 (by rw [he_v84]; rfl) h_v82 h_v83 hinv29 h64 as ⟨v84, s30, hinv30, h_v84⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v82 h_v83 he_v84 hinv29 e_v84 s29 v82 v83
  have h_ite_v134 := (show if_72_eo__24run_5fevaluate s30 v84 v5 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_72_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s30
    rcases Store.boolean_value_term h_v84 with ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v85, s31, hinv31, h_v85⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v84 v84
      store_step with ih.eo__24eo_5ftypeof s31 v85 _ hinv31 h64 (hG.rem hrem) h_v85 as ⟨v86, s32, hinv32, h_v86⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v85 v85
      store_step with ih.eo__24bv_5fbitwidth s32 v86 _ hinv32 h64 (hG.rem hrem) h_v86 as ⟨v87, s33, hinv33, h_v87⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v86 v86
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s33 1#u32 (-1) (by rfl) hinv33 h64 as ⟨v88, s34, hinv34, h_v88⟩ growing hG carrying h_v2 h_v5 h_v70 h_v87 dropping
      step as ⟨e_v89, he_v89⟩
      store_step with Store.builtin_spec_add s34 e_v89 (by rw [he_v89]; rfl) h_v87 h_v88 hinv34 h64 as ⟨v89, s35, hinv35, h_v89⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v87 h_v88 he_v89 e_v89 v87 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s35 e_v90 (by rw [he_v90]; rfl) h_v89 hinv35 h64 as ⟨v90, s36, hinv36, h_v90⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v113 := (show if_70_eo__24run_5fevaluate s36 v90 v5 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_70_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24run_5fevaluate s36 v5 _ hinv36 h64 (hG.rem hrem) h_v5 as ⟨v91, s37, hinv37, h_v91⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24eo_5ftypeof s37 v91 _ hinv37 h64 (hG.rem hrem) h_v91 as ⟨v92, s38, hinv38, h_v92⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v91 v91
          store_step with ih.eo__24bv_5fbitwidth s38 v92 _ hinv38 h64 (hG.rem hrem) h_v92 as ⟨v93, s39, hinv39, h_v93⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v92 v92
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s39 1#u32 (-1) (by rfl) hinv39 h64 as ⟨v94, s40, hinv40, h_v94⟩ growing hG carrying h_v2 h_v5 h_v70 h_v93 dropping
          step as ⟨e_v95, he_v95⟩
          store_step with Store.builtin_spec_add s40 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v93 h_v94 he_v95 e_v95 v93 v94
          step as ⟨e_v96, he_v96⟩
          store_step with Store.builtin_spec_is_neg s41 e_v96 (by rw [he_v96]; rfl) h_v95 hinv41 h64 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v95 he_v96 e_v96 v95
          have h_ite_v105 := (show if_69_eo__24run_5fevaluate s42 v96 v5 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_69_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by rfl) hinv42 h64 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v96 v96
              ite_done hinv43 hG with (eo_ite_true_rep _ hx_97 h_v97)
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 2#u32 (2) (by rfl) hinv42 h64 as ⟨v98, s43, hinv43, h_v98⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v96 v96
              store_step with ih.eo__24run_5fevaluate s43 v5 _ hinv43 h64 (hG.rem hrem) h_v5 as ⟨v99, s44, hinv44, h_v99⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping
              store_step with ih.eo__24eo_5ftypeof s44 v99 _ hinv44 h64 (hG.rem hrem) h_v99 as ⟨v100, s45, hinv45, h_v100⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v99 v99
              store_step with ih.eo__24bv_5fbitwidth s45 v100 _ hinv45 h64 (hG.rem hrem) h_v100 as ⟨v101, s46, hinv46, h_v101⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v100 v100
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s46 1#u32 (-1) (by rfl) hinv46 h64 as ⟨v102, s47, hinv47, h_v102⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 h_v101 dropping
              step as ⟨e_v103, he_v103⟩
              store_step with Store.builtin_spec_add s47 e_v103 (by rw [he_v103]; rfl) h_v101 h_v102 hinv47 h64 as ⟨v103, s48, hinv48, h_v103⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v101 h_v102 he_v103 e_v103 v101 v102
              step as ⟨e_v104, he_v104⟩
              store_step with Store.builtin_spec_pow s48 e_v104 (by rw [he_v104]; rfl) h_v98 h_v103 hinv48 h64 as ⟨v104, s49, hinv49, h_v104⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v103 h_v98 he_v104 e_v104 v103 v98
              ite_done hinv49 hG with (eo_ite_false_rep _ hx_97 h_v104)
            · ite_branch hbv_97
              ite_stuck hinv42 hG with hx_97)
          store_step with h_ite_v105 as ⟨v105, s43, hinv43, h_v105⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v105 h_v96 v96
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_91 h_v105)
        · ite_branch hbv_91
          store_step with CtorSpec.eo_int_2epow2.constant s36 hinv36 h64 as ⟨v106, s37, hinv37, h_v106⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24run_5fevaluate s37 v5 _ hinv37 h64 (hG.rem hrem) h_v5 as ⟨v107, s38, hinv38, h_v107⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping
          store_step with ih.eo__24eo_5ftypeof s38 v107 _ hinv38 h64 (hG.rem hrem) h_v107 as ⟨v108, s39, hinv39, h_v108⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v107 v107
          store_step with ih.eo__24bv_5fbitwidth s39 v108 _ hinv39 h64 (hG.rem hrem) h_v108 as ⟨v109, s40, hinv40, h_v109⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v108 v108
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s40 1#u32 (-1) (by rfl) hinv40 h64 as ⟨v110, s41, hinv41, h_v110⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 h_v109 dropping
          step as ⟨e_v111, he_v111⟩
          store_step with Store.builtin_spec_add s41 e_v111 (by rw [he_v111]; rfl) h_v109 h_v110 hinv41 h64 as ⟨v111, s42, hinv42, h_v111⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v109 h_v110 he_v111 e_v111 v109 v110
          store_step with Store.apply_mk_rep s42 v106 v111 _ _ hinv42 h64 h_v106 h_v111 as ⟨v112, s43, hinv43, h_v112⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v106 h_v111 v106 v111
          ite_done hinv43 hG with (eo_ite_false_rep _ hx_91 h_v112)
        · ite_branch hbv_91
          ite_stuck hinv36 hG with hx_91)
      store_step with h_ite_v113 as ⟨v113, s37, hinv37, h_v113⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v113 h_v90 v90
      step as ⟨e_v114, he_v114⟩
      store_step with Store.builtin_spec_neg s37 e_v114 (by rw [he_v114]; rfl) h_v113 hinv37 h64 as ⟨v114, s38, hinv38, h_v114⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v113 he_v114 e_v114 v113
      store_step with ih.eo__24run_5fevaluate s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v115, s39, hinv39, h_v115⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s39 0#u32 (0) (by rfl) hinv39 h64 as ⟨v116, s40, hinv40, h_v116⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 dropping
      store_step with ih.eo__24run_5fevaluate s40 v5 _ hinv40 h64 (hG.rem hrem) h_v5 as ⟨v117, s41, hinv41, h_v117⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping hinv40 s40
      store_step with ih.eo__24eo_5ftypeof s41 v117 _ hinv41 h64 (hG.rem hrem) h_v117 as ⟨v118, s42, hinv42, h_v118⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v117 hinv41 s41 v117
      store_step with ih.eo__24bv_5fbitwidth s42 v118 _ hinv42 h64 (hG.rem hrem) h_v118 as ⟨v119, s43, hinv43, h_v119⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v118 hinv42 s42 v118
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s43 2#u32 (-2) (by rfl) hinv43 h64 as ⟨v120, s44, hinv44, h_v120⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 h_v119 dropping hinv43 s43
      step as ⟨e_v121, he_v121⟩
      store_step with Store.builtin_spec_add s44 e_v121 (by rw [he_v121]; rfl) h_v119 h_v120 hinv44 h64 as ⟨v121, s45, hinv45, h_v121⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v119 h_v120 he_v121 hinv44 e_v121 s44 v119 v120
      step as ⟨e_v122, he_v122⟩
      store_step with Store.builtin_spec_extract s45 e_v122 (by rw [he_v122]; rfl) h_v115 h_v116 h_v121 hinv45 h64 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping h_v115 h_v116 h_v121 he_v122 hinv45 e_v122 s45 v115 v116 v121
      step as ⟨e_v123, he_v123⟩
      store_step with Store.builtin_spec_to_z s46 e_v123 (by rw [he_v123]; rfl) h_v122 hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping h_v122 he_v123 hinv46 e_v123 s46 v122
      step as ⟨e_v124, he_v124⟩
      store_step with Store.builtin_spec_add s47 e_v124 (by rw [he_v124]; rfl) h_v114 h_v123 hinv47 h64 as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v114 h_v123 he_v124 hinv47 e_v124 s47 v114 v123
      ite_done hinv48 hG with (eo_ite_true_rep _ hx_85 h_v124)
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v125, s31, hinv31, h_v125⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v84 v84
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v126, s32, hinv32, h_v126⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 dropping
      store_step with ih.eo__24run_5fevaluate s32 v5 _ hinv32 h64 (hG.rem hrem) h_v5 as ⟨v127, s33, hinv33, h_v127⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping
      store_step with ih.eo__24eo_5ftypeof s33 v127 _ hinv33 h64 (hG.rem hrem) h_v127 as ⟨v128, s34, hinv34, h_v128⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v127 v127
      store_step with ih.eo__24bv_5fbitwidth s34 v128 _ hinv34 h64 (hG.rem hrem) h_v128 as ⟨v129, s35, hinv35, h_v129⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v128 hinv34 s34 v128
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s35 2#u32 (-2) (by rfl) hinv35 h64 as ⟨v130, s36, hinv36, h_v130⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 h_v129 dropping hinv35 s35
      step as ⟨e_v131, he_v131⟩
      store_step with Store.builtin_spec_add s36 e_v131 (by rw [he_v131]; rfl) h_v129 h_v130 hinv36 h64 as ⟨v131, s37, hinv37, h_v131⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v129 h_v130 he_v131 hinv36 e_v131 s36 v129 v130
      step as ⟨e_v132, he_v132⟩
      store_step with Store.builtin_spec_extract s37 e_v132 (by rw [he_v132]; rfl) h_v125 h_v126 h_v131 hinv37 h64 as ⟨v132, s38, hinv38, h_v132⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v125 h_v126 h_v131 he_v132 hinv37 e_v132 s37 v125 v126 v131
      step as ⟨e_v133, he_v133⟩
      store_step with Store.builtin_spec_to_z s38 e_v133 (by rw [he_v133]; rfl) h_v132 hinv38 h64 as ⟨v133, s39, hinv39, h_v133⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v132 he_v133 hinv38 e_v133 s38 v132
      ite_done hinv39 hG with (eo_ite_false_rep _ hx_85 h_v133)
    · ite_branch hbv_85
      ite_stuck hinv30 hG with hx_85)
  store_step with h_ite_v134 as ⟨v134, s31, hinv31, h_v134⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v134 h_v84 hinv30 s30 v84
  step as ⟨e_v135, he_v135⟩
  store_step with Store.builtin_spec_gt s31 e_v135 (by rw [he_v135]; rfl) h_v70 h_v134 hinv31 h64 as ⟨v135, s32, hinv32, h_v135⟩ growing hG carrying h_v2 h_v5 dropping h_v134 h_v70 he_v135 hinv31 e_v135 s31 v134 v70
  store_step with ih.eo__24run_5fevaluate s32 v5 _ hinv32 h64 (hG.rem hrem) h_v5 as ⟨v136, s33, hinv33, h_v136⟩ growing hG carrying h_v2 h_v5 h_v135 dropping hinv32 s32
  tail_step_some with case_64_eo__24run_5fevaluate_more_83 n ih s33 v5 v136 v2 v135 hinv33 h64 (hG.rem hrem) h_v5 h_v136 h_v2 h_v135 hn_v5 hn_v2 unfolding more_83_eo__24run_5fevaluate as ⟨v265, s64, hinv64, h_v265⟩ growing hG
  case_done hinv64 hG with h_v265 in EoCases.__run_evaluate.case_64 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 64 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_64_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_64_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_64 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_64 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_64_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsle as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsle) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_64
  · simp only [ite_true]
    exact case_64_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_65_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_65_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_65 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_65 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_65_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_65
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_65
  store_step with CtorSpec.eo_bvsgt.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_65
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24eo_5ftypeof s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  store_step with ih.eo__24run_5fevaluate s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 v13 _ hinv8 h64 (hG.rem hrem) h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v13 hinv8 s8 v13
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v14 hinv9 s9 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 h_v15 dropping hinv10 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_add s11 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v15 h_v16 he_v17 hinv11 e_v17 s11 v15 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_extract s12 e_v18 (by rw [he_v18]; rfl) h_v7 h_v12 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v17 h_v7 he_v18 hinv12 e_v18 s12 v12 v17 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s13 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v18 dropping hinv13 s13
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_eq s14 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
  have h_ite_v70 := (show if_89_eo__24run_5fevaluate s15 v20 v5 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_89_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s15
    rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v5 _ hinv15 h64 (hG.rem hrem) h_v5 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      store_step with ih.eo__24eo_5ftypeof s16 v21 _ hinv16 h64 (hG.rem hrem) h_v21 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v21 v21
      store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v22 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s18 1#u32 (-1) (by rfl) hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_add s19 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 he_v25 e_v25 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_is_z s20 e_v26 (by rw [he_v26]; rfl) h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 he_v26 e_v26 v25
      have h_ite_v49 := (show if_87_eo__24run_5fevaluate s21 v26 v5 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_87_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s21
        rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
        · ite_branch hbv_27
          store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24eo_5ftypeof s22 v27 _ hinv22 h64 (hG.rem hrem) h_v27 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
          store_step with ih.eo__24bv_5fbitwidth s23 v28 _ hinv23 h64 (hG.rem hrem) h_v28 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 dropping h_v28 v28
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s24 1#u32 (-1) (by rfl) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v29 dropping
          step as ⟨e_v31, he_v31⟩
          store_step with Store.builtin_spec_add s25 e_v31 (by rw [he_v31]; rfl) h_v29 h_v30 hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 dropping h_v29 h_v30 he_v31 e_v31 v29 v30
          step as ⟨e_v32, he_v32⟩
          store_step with Store.builtin_spec_is_neg s26 e_v32 (by rw [he_v32]; rfl) h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v31 he_v32 e_v32 v31
          have h_ite_v41 := (show if_86_eo__24run_5fevaluate s27 v32 v5 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_86_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s27
            rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              ite_done hinv28 hG with (eo_ite_true_rep _ hx_33 h_v33)
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 2#u32 (2) (by rfl) hinv27 h64 as ⟨v34, s28, hinv28, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              store_step with ih.eo__24run_5fevaluate s28 v5 _ hinv28 h64 (hG.rem hrem) h_v5 as ⟨v35, s29, hinv29, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping
              store_step with ih.eo__24eo_5ftypeof s29 v35 _ hinv29 h64 (hG.rem hrem) h_v35 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v35 v35
              store_step with ih.eo__24bv_5fbitwidth s30 v36 _ hinv30 h64 (hG.rem hrem) h_v36 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v36 v36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s31 1#u32 (-1) (by rfl) hinv31 h64 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v37 dropping
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_add s32 e_v39 (by rw [he_v39]; rfl) h_v37 h_v38 hinv32 h64 as ⟨v39, s33, hinv33, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v37 h_v38 he_v39 e_v39 v37 v38
              step as ⟨e_v40, he_v40⟩
              store_step with Store.builtin_spec_pow s33 e_v40 (by rw [he_v40]; rfl) h_v34 h_v39 hinv33 h64 as ⟨v40, s34, hinv34, h_v40⟩ growing hG carrying h_v2 h_v5 dropping h_v34 h_v39 he_v40 e_v40 v34 v39
              ite_done hinv34 hG with (eo_ite_false_rep _ hx_33 h_v40)
            · ite_branch hbv_33
              ite_stuck hinv27 hG with hx_33)
          store_step with h_ite_v41 as ⟨v41, s28, hinv28, h_v41⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v41 h_v32 v32
          ite_done hinv28 hG with (eo_ite_true_rep _ hx_27 h_v41)
        · ite_branch hbv_27
          store_step with CtorSpec.eo_int_2epow2.constant s21 hinv21 h64 as ⟨v42, s22, hinv22, h_v42⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24run_5fevaluate s22 v5 _ hinv22 h64 (hG.rem hrem) h_v5 as ⟨v43, s23, hinv23, h_v43⟩ growing hG carrying h_v2 h_v5 h_v42 dropping
          store_step with ih.eo__24eo_5ftypeof s23 v43 _ hinv23 h64 (hG.rem hrem) h_v43 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v43 v43
          store_step with ih.eo__24bv_5fbitwidth s24 v44 _ hinv24 h64 (hG.rem hrem) h_v44 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v44 v44
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v46, s26, hinv26, h_v46⟩ growing hG carrying h_v2 h_v5 h_v42 h_v45 dropping
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_add s26 e_v47 (by rw [he_v47]; rfl) h_v45 h_v46 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v45 h_v46 he_v47 e_v47 v45 v46
          store_step with Store.apply_mk_rep s27 v42 v47 _ _ hinv27 h64 h_v42 h_v47 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v5 dropping h_v42 h_v47 v42 v47
          ite_done hinv28 hG with (eo_ite_false_rep _ hx_27 h_v48)
        · ite_branch hbv_27
          ite_stuck hinv21 hG with hx_27)
      store_step with h_ite_v49 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v49 h_v26 v26
      step as ⟨e_v50, he_v50⟩
      store_step with Store.builtin_spec_neg s22 e_v50 (by rw [he_v50]; rfl) h_v49 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_v2 h_v5 dropping h_v49 he_v50 e_v50 v49
      store_step with ih.eo__24run_5fevaluate s23 v5 _ hinv23 h64 (hG.rem hrem) h_v5 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v50 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 dropping
      store_step with ih.eo__24run_5fevaluate s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping
      store_step with ih.eo__24eo_5ftypeof s26 v53 _ hinv26 h64 (hG.rem hrem) h_v53 as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v53 v53
      store_step with ih.eo__24bv_5fbitwidth s27 v54 _ hinv27 h64 (hG.rem hrem) h_v54 as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v54 v54
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s28 2#u32 (-2) (by rfl) hinv28 h64 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 h_v55 dropping
      step as ⟨e_v57, he_v57⟩
      store_step with Store.builtin_spec_add s29 e_v57 (by rw [he_v57]; rfl) h_v55 h_v56 hinv29 h64 as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v55 h_v56 he_v57 e_v57 v55 v56
      step as ⟨e_v58, he_v58⟩
      store_step with Store.builtin_spec_extract s30 e_v58 (by rw [he_v58]; rfl) h_v51 h_v52 h_v57 hinv30 h64 as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v51 h_v52 h_v57 he_v58 e_v58 v51 v52 v57
      step as ⟨e_v59, he_v59⟩
      store_step with Store.builtin_spec_to_z s31 e_v59 (by rw [he_v59]; rfl) h_v58 hinv31 h64 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v58 he_v59 e_v59 v58
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_add s32 e_v60 (by rw [he_v60]; rfl) h_v50 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 dropping h_v50 h_v59 he_v60 e_v60 v50 v59
      ite_done hinv33 hG with (eo_ite_true_rep _ hx_21 h_v60)
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v5 _ hinv15 h64 (hG.rem hrem) h_v5 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_v2 h_v5 h_v61 dropping
      store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_v2 h_v61 h_v62 dropping h_v5 v5
      store_step with ih.eo__24eo_5ftypeof s18 v63 _ hinv18 h64 (hG.rem hrem) h_v63 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_v2 h_v61 h_v62 dropping h_v63 v63
      store_step with ih.eo__24bv_5fbitwidth s19 v64 _ hinv19 h64 (hG.rem hrem) h_v64 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_v2 h_v61 h_v62 dropping h_v64 v64
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s20 2#u32 (-2) (by rfl) hinv20 h64 as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v2 h_v61 h_v62 h_v65 dropping
      step as ⟨e_v67, he_v67⟩
      store_step with Store.builtin_spec_add s21 e_v67 (by rw [he_v67]; rfl) h_v65 h_v66 hinv21 h64 as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v2 h_v61 h_v62 dropping h_v65 h_v66 he_v67 e_v67 v65 v66
      step as ⟨e_v68, he_v68⟩
      store_step with Store.builtin_spec_extract s22 e_v68 (by rw [he_v68]; rfl) h_v61 h_v62 h_v67 hinv22 h64 as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v2 dropping h_v61 h_v62 h_v67 he_v68 e_v68 v61 v62 v67
      step as ⟨e_v69, he_v69⟩
      store_step with Store.builtin_spec_to_z s23 e_v69 (by rw [he_v69]; rfl) h_v68 hinv23 h64 as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying h_v2 dropping h_v68 he_v69 e_v69 v68
      ite_done hinv24 hG with (eo_ite_false_rep _ hx_21 h_v69)
    · ite_branch hbv_21
      ite_stuck hinv15 hG with hx_21)
  store_step with h_ite_v70 as ⟨v70, s16, hinv16, h_v70⟩ growing hG carrying h_v2 dropping h_ite_v70 h_v20 h_v5 hinv15 s15 v20 v5
  store_step with ih.eo__24run_5fevaluate s16 v2 _ hinv16 h64 (hG.rem hrem) h_v2 as ⟨v71, s17, hinv17, h_v71⟩ growing hG carrying h_v2 h_v70 dropping hinv16 s16
  store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v72, s18, hinv18, h_v72⟩ growing hG carrying h_v2 h_v70 h_v71 dropping hinv17 s17
  store_step with ih.eo__24eo_5ftypeof s18 v72 _ hinv18 h64 (hG.rem hrem) h_v72 as ⟨v73, s19, hinv19, h_v73⟩ growing hG carrying h_v2 h_v70 h_v71 dropping h_v72 hinv18 s18 v72
  store_step with ih.eo__24bv_5fbitwidth s19 v73 _ hinv19 h64 (hG.rem hrem) h_v73 as ⟨v74, s20, hinv20, h_v74⟩ growing hG carrying h_v2 h_v70 h_v71 dropping h_v73 hinv19 s19 v73
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v75, s21, hinv21, h_v75⟩ growing hG carrying h_v2 h_v70 h_v71 h_v74 dropping hinv20 s20
  step as ⟨e_v76, he_v76⟩
  store_step with Store.builtin_spec_add s21 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv21 h64 as ⟨v76, s22, hinv22, h_v76⟩ growing hG carrying h_v2 h_v70 h_v71 dropping h_v74 h_v75 he_v76 hinv21 e_v76 s21 v74 v75
  store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v77, s23, hinv23, h_v77⟩ growing hG carrying h_v2 h_v70 h_v71 h_v76 dropping hinv22 s22
  store_step with ih.eo__24eo_5ftypeof s23 v77 _ hinv23 h64 (hG.rem hrem) h_v77 as ⟨v78, s24, hinv24, h_v78⟩ growing hG carrying h_v2 h_v70 h_v71 h_v76 dropping h_v77 hinv23 s23 v77
  store_step with ih.eo__24bv_5fbitwidth s24 v78 _ hinv24 h64 (hG.rem hrem) h_v78 as ⟨v79, s25, hinv25, h_v79⟩ growing hG carrying h_v2 h_v70 h_v71 h_v76 dropping h_v78 hinv24 s24 v78
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v80, s26, hinv26, h_v80⟩ growing hG carrying h_v2 h_v70 h_v71 h_v76 h_v79 dropping hinv25 s25
  step as ⟨e_v81, he_v81⟩
  store_step with Store.builtin_spec_add s26 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv26 h64 as ⟨v81, s27, hinv27, h_v81⟩ growing hG carrying h_v2 h_v70 h_v71 h_v76 dropping h_v79 h_v80 he_v81 hinv26 e_v81 s26 v79 v80
  step as ⟨e_v82, he_v82⟩
  store_step with Store.builtin_spec_extract s27 e_v82 (by rw [he_v82]; rfl) h_v71 h_v76 h_v81 hinv27 h64 as ⟨v82, s28, hinv28, h_v82⟩ growing hG carrying h_v2 h_v70 dropping h_v71 h_v76 h_v81 he_v82 hinv27 e_v82 s27 v71 v76 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v83, s29, hinv29, h_v83⟩ growing hG carrying h_v2 h_v70 h_v82 dropping hinv28 s28
  step as ⟨e_v84, he_v84⟩
  store_step with Store.builtin_spec_eq s29 e_v84 (by rw [he_v84]; rfl) h_v82 h_v83 hinv29 h64 as ⟨v84, s30, hinv30, h_v84⟩ growing hG carrying h_v2 h_v70 dropping h_v82 h_v83 he_v84 hinv29 e_v84 s29 v82 v83
  have h_ite_v134 := (show if_93_eo__24run_5fevaluate s30 v84 v2 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_93_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s30
    rcases Store.boolean_value_term h_v84 with ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v2 _ hinv30 h64 (hG.rem hrem) h_v2 as ⟨v85, s31, hinv31, h_v85⟩ growing hG carrying h_v2 h_v70 dropping h_v84 v84
      store_step with ih.eo__24eo_5ftypeof s31 v85 _ hinv31 h64 (hG.rem hrem) h_v85 as ⟨v86, s32, hinv32, h_v86⟩ growing hG carrying h_v2 h_v70 dropping h_v85 v85
      store_step with ih.eo__24bv_5fbitwidth s32 v86 _ hinv32 h64 (hG.rem hrem) h_v86 as ⟨v87, s33, hinv33, h_v87⟩ growing hG carrying h_v2 h_v70 dropping h_v86 v86
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s33 1#u32 (-1) (by rfl) hinv33 h64 as ⟨v88, s34, hinv34, h_v88⟩ growing hG carrying h_v2 h_v70 h_v87 dropping
      step as ⟨e_v89, he_v89⟩
      store_step with Store.builtin_spec_add s34 e_v89 (by rw [he_v89]; rfl) h_v87 h_v88 hinv34 h64 as ⟨v89, s35, hinv35, h_v89⟩ growing hG carrying h_v2 h_v70 dropping h_v87 h_v88 he_v89 e_v89 v87 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s35 e_v90 (by rw [he_v90]; rfl) h_v89 hinv35 h64 as ⟨v90, s36, hinv36, h_v90⟩ growing hG carrying h_v2 h_v70 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v113 := (show if_91_eo__24run_5fevaluate s36 v90 v2 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_91_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24run_5fevaluate s36 v2 _ hinv36 h64 (hG.rem hrem) h_v2 as ⟨v91, s37, hinv37, h_v91⟩ growing hG carrying h_v2 h_v70 dropping h_v90 v90
          store_step with ih.eo__24eo_5ftypeof s37 v91 _ hinv37 h64 (hG.rem hrem) h_v91 as ⟨v92, s38, hinv38, h_v92⟩ growing hG carrying h_v2 h_v70 dropping h_v91 v91
          store_step with ih.eo__24bv_5fbitwidth s38 v92 _ hinv38 h64 (hG.rem hrem) h_v92 as ⟨v93, s39, hinv39, h_v93⟩ growing hG carrying h_v2 h_v70 dropping h_v92 v92
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s39 1#u32 (-1) (by rfl) hinv39 h64 as ⟨v94, s40, hinv40, h_v94⟩ growing hG carrying h_v2 h_v70 h_v93 dropping
          step as ⟨e_v95, he_v95⟩
          store_step with Store.builtin_spec_add s40 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v70 dropping h_v93 h_v94 he_v95 e_v95 v93 v94
          step as ⟨e_v96, he_v96⟩
          store_step with Store.builtin_spec_is_neg s41 e_v96 (by rw [he_v96]; rfl) h_v95 hinv41 h64 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v70 dropping h_v95 he_v96 e_v96 v95
          have h_ite_v105 := (show if_90_eo__24run_5fevaluate s42 v96 v2 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_90_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by rfl) hinv42 h64 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v70 dropping h_v96 v96
              ite_done hinv43 hG with (eo_ite_true_rep _ hx_97 h_v97)
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 2#u32 (2) (by rfl) hinv42 h64 as ⟨v98, s43, hinv43, h_v98⟩ growing hG carrying h_v2 h_v70 dropping h_v96 v96
              store_step with ih.eo__24run_5fevaluate s43 v2 _ hinv43 h64 (hG.rem hrem) h_v2 as ⟨v99, s44, hinv44, h_v99⟩ growing hG carrying h_v2 h_v70 h_v98 dropping
              store_step with ih.eo__24eo_5ftypeof s44 v99 _ hinv44 h64 (hG.rem hrem) h_v99 as ⟨v100, s45, hinv45, h_v100⟩ growing hG carrying h_v2 h_v70 h_v98 dropping h_v99 v99
              store_step with ih.eo__24bv_5fbitwidth s45 v100 _ hinv45 h64 (hG.rem hrem) h_v100 as ⟨v101, s46, hinv46, h_v101⟩ growing hG carrying h_v2 h_v70 h_v98 dropping h_v100 v100
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s46 1#u32 (-1) (by rfl) hinv46 h64 as ⟨v102, s47, hinv47, h_v102⟩ growing hG carrying h_v2 h_v70 h_v98 h_v101 dropping
              step as ⟨e_v103, he_v103⟩
              store_step with Store.builtin_spec_add s47 e_v103 (by rw [he_v103]; rfl) h_v101 h_v102 hinv47 h64 as ⟨v103, s48, hinv48, h_v103⟩ growing hG carrying h_v2 h_v70 h_v98 dropping h_v101 h_v102 he_v103 e_v103 v101 v102
              step as ⟨e_v104, he_v104⟩
              store_step with Store.builtin_spec_pow s48 e_v104 (by rw [he_v104]; rfl) h_v98 h_v103 hinv48 h64 as ⟨v104, s49, hinv49, h_v104⟩ growing hG carrying h_v2 h_v70 dropping h_v103 h_v98 he_v104 e_v104 v103 v98
              ite_done hinv49 hG with (eo_ite_false_rep _ hx_97 h_v104)
            · ite_branch hbv_97
              ite_stuck hinv42 hG with hx_97)
          store_step with h_ite_v105 as ⟨v105, s43, hinv43, h_v105⟩ growing hG carrying h_v2 h_v70 dropping h_ite_v105 h_v96 v96
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_91 h_v105)
        · ite_branch hbv_91
          store_step with CtorSpec.eo_int_2epow2.constant s36 hinv36 h64 as ⟨v106, s37, hinv37, h_v106⟩ growing hG carrying h_v2 h_v70 dropping h_v90 v90
          store_step with ih.eo__24run_5fevaluate s37 v2 _ hinv37 h64 (hG.rem hrem) h_v2 as ⟨v107, s38, hinv38, h_v107⟩ growing hG carrying h_v2 h_v70 h_v106 dropping
          store_step with ih.eo__24eo_5ftypeof s38 v107 _ hinv38 h64 (hG.rem hrem) h_v107 as ⟨v108, s39, hinv39, h_v108⟩ growing hG carrying h_v2 h_v70 h_v106 dropping h_v107 v107
          store_step with ih.eo__24bv_5fbitwidth s39 v108 _ hinv39 h64 (hG.rem hrem) h_v108 as ⟨v109, s40, hinv40, h_v109⟩ growing hG carrying h_v2 h_v70 h_v106 dropping h_v108 v108
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s40 1#u32 (-1) (by rfl) hinv40 h64 as ⟨v110, s41, hinv41, h_v110⟩ growing hG carrying h_v2 h_v70 h_v106 h_v109 dropping
          step as ⟨e_v111, he_v111⟩
          store_step with Store.builtin_spec_add s41 e_v111 (by rw [he_v111]; rfl) h_v109 h_v110 hinv41 h64 as ⟨v111, s42, hinv42, h_v111⟩ growing hG carrying h_v2 h_v70 h_v106 dropping h_v109 h_v110 he_v111 e_v111 v109 v110
          store_step with Store.apply_mk_rep s42 v106 v111 _ _ hinv42 h64 h_v106 h_v111 as ⟨v112, s43, hinv43, h_v112⟩ growing hG carrying h_v2 h_v70 dropping h_v106 h_v111 v106 v111
          ite_done hinv43 hG with (eo_ite_false_rep _ hx_91 h_v112)
        · ite_branch hbv_91
          ite_stuck hinv36 hG with hx_91)
      store_step with h_ite_v113 as ⟨v113, s37, hinv37, h_v113⟩ growing hG carrying h_v2 h_v70 dropping h_ite_v113 h_v90 v90
      step as ⟨e_v114, he_v114⟩
      store_step with Store.builtin_spec_neg s37 e_v114 (by rw [he_v114]; rfl) h_v113 hinv37 h64 as ⟨v114, s38, hinv38, h_v114⟩ growing hG carrying h_v2 h_v70 dropping h_v113 he_v114 e_v114 v113
      store_step with ih.eo__24run_5fevaluate s38 v2 _ hinv38 h64 (hG.rem hrem) h_v2 as ⟨v115, s39, hinv39, h_v115⟩ growing hG carrying h_v2 h_v70 h_v114 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s39 0#u32 (0) (by rfl) hinv39 h64 as ⟨v116, s40, hinv40, h_v116⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 dropping
      store_step with ih.eo__24run_5fevaluate s40 v2 _ hinv40 h64 (hG.rem hrem) h_v2 as ⟨v117, s41, hinv41, h_v117⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 h_v116 dropping hinv40 s40
      store_step with ih.eo__24eo_5ftypeof s41 v117 _ hinv41 h64 (hG.rem hrem) h_v117 as ⟨v118, s42, hinv42, h_v118⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 h_v116 dropping h_v117 hinv41 s41 v117
      store_step with ih.eo__24bv_5fbitwidth s42 v118 _ hinv42 h64 (hG.rem hrem) h_v118 as ⟨v119, s43, hinv43, h_v119⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 h_v116 dropping h_v118 hinv42 s42 v118
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s43 2#u32 (-2) (by rfl) hinv43 h64 as ⟨v120, s44, hinv44, h_v120⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 h_v116 h_v119 dropping hinv43 s43
      step as ⟨e_v121, he_v121⟩
      store_step with Store.builtin_spec_add s44 e_v121 (by rw [he_v121]; rfl) h_v119 h_v120 hinv44 h64 as ⟨v121, s45, hinv45, h_v121⟩ growing hG carrying h_v2 h_v70 h_v114 h_v115 h_v116 dropping h_v119 h_v120 he_v121 hinv44 e_v121 s44 v119 v120
      step as ⟨e_v122, he_v122⟩
      store_step with Store.builtin_spec_extract s45 e_v122 (by rw [he_v122]; rfl) h_v115 h_v116 h_v121 hinv45 h64 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_v2 h_v70 h_v114 dropping h_v115 h_v116 h_v121 he_v122 hinv45 e_v122 s45 v115 v116 v121
      step as ⟨e_v123, he_v123⟩
      store_step with Store.builtin_spec_to_z s46 e_v123 (by rw [he_v123]; rfl) h_v122 hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_v2 h_v70 h_v114 dropping h_v122 he_v123 hinv46 e_v123 s46 v122
      step as ⟨e_v124, he_v124⟩
      store_step with Store.builtin_spec_add s47 e_v124 (by rw [he_v124]; rfl) h_v114 h_v123 hinv47 h64 as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_v2 h_v70 dropping h_v114 h_v123 he_v124 hinv47 e_v124 s47 v114 v123
      ite_done hinv48 hG with (eo_ite_true_rep _ hx_85 h_v124)
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v2 _ hinv30 h64 (hG.rem hrem) h_v2 as ⟨v125, s31, hinv31, h_v125⟩ growing hG carrying h_v2 h_v70 dropping h_v84 v84
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v126, s32, hinv32, h_v126⟩ growing hG carrying h_v2 h_v70 h_v125 dropping
      store_step with ih.eo__24run_5fevaluate s32 v2 _ hinv32 h64 (hG.rem hrem) h_v2 as ⟨v127, s33, hinv33, h_v127⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v2 v2
      store_step with ih.eo__24eo_5ftypeof s33 v127 _ hinv33 h64 (hG.rem hrem) h_v127 as ⟨v128, s34, hinv34, h_v128⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v127 hinv33 s33 v127
      store_step with ih.eo__24bv_5fbitwidth s34 v128 _ hinv34 h64 (hG.rem hrem) h_v128 as ⟨v129, s35, hinv35, h_v129⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v128 hinv34 s34 v128
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s35 2#u32 (-2) (by rfl) hinv35 h64 as ⟨v130, s36, hinv36, h_v130⟩ growing hG carrying h_v70 h_v125 h_v126 h_v129 dropping hinv35 s35
      step as ⟨e_v131, he_v131⟩
      store_step with Store.builtin_spec_add s36 e_v131 (by rw [he_v131]; rfl) h_v129 h_v130 hinv36 h64 as ⟨v131, s37, hinv37, h_v131⟩ growing hG carrying h_v70 h_v125 h_v126 dropping h_v129 h_v130 he_v131 hinv36 e_v131 s36 v129 v130
      step as ⟨e_v132, he_v132⟩
      store_step with Store.builtin_spec_extract s37 e_v132 (by rw [he_v132]; rfl) h_v125 h_v126 h_v131 hinv37 h64 as ⟨v132, s38, hinv38, h_v132⟩ growing hG carrying h_v70 dropping h_v125 h_v126 h_v131 he_v132 hinv37 e_v132 s37 v125 v126 v131
      step as ⟨e_v133, he_v133⟩
      store_step with Store.builtin_spec_to_z s38 e_v133 (by rw [he_v133]; rfl) h_v132 hinv38 h64 as ⟨v133, s39, hinv39, h_v133⟩ growing hG carrying h_v70 dropping h_v132 he_v133 hinv38 e_v133 s38 v132
      ite_done hinv39 hG with (eo_ite_false_rep _ hx_85 h_v133)
    · ite_branch hbv_85
      ite_stuck hinv30 hG with hx_85)
  store_step with h_ite_v134 as ⟨v134, s31, hinv31, h_v134⟩ growing hG carrying h_v70 dropping h_ite_v134 h_v2 h_v84 hinv30 s30 v2 v84
  step as ⟨e_v135, he_v135⟩
  store_step with Store.builtin_spec_gt s31 e_v135 (by rw [he_v135]; rfl) h_v70 h_v134 hinv31 h64 as ⟨v135, s32, hinv32, h_v135⟩ growing hG carrying dropping h_v134 h_v70 he_v135 hinv31 e_v135 s31 v134 v70
  case_done hinv32 hG with h_v135 in EoCases.__run_evaluate.case_65 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 65 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_65_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_65_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_65 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_65 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_65_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsgt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsgt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_65
  · simp only [ite_true]
    exact case_65_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
/-- A statement of case 66 of `$run_evaluate`, proved on its own (`lift_pass`). -/
theorem case_66_eo__24run_5fevaluate_more_114 (n : Nat) (ih : Specs n) (s33 : Store) (v5 v136 v2 v135 : Term) {x_v5 x_v136 x_v2 x_v135 : Eo.Term}
    (hinv33 : s33.Inv) (h64 : Platform64) (hrem : s33.remaining ≤ n) (h_v5 : Represents.rep s33 v5 x_v5) (h_v136 : Represents.rep s33 v136 x_v136) (h_v2 : Represents.rep s33 v2 x_v2) (h_v135 : Represents.rep s33 v135 x_v135) (hn_v5 : x_v5 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    more_114_eo__24run_5fevaluate s33 v5 v136 v2 v135 ⦃ r s' => s'.Inv ∧ s33.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) => Represents.rep s' t (Eo.__eo_or x_v135 (Eo.__eo_eq (Eo.__eo_ite (Eo.__eo_eq (Eo.__eo_extract x_v136 (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1))) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.Term.Binary (1) (1))) (Eo.__eo_add (Eo.__eo_neg (Eo.__eo_ite (Eo.__eo_is_z (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.__eo_ite (Eo.__eo_is_neg (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))) (Eo.Term.Numeral (0)) (Eo.__eo_pow (Eo.Term.Numeral (2)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1))))) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.int_pow2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-1)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v5) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v5) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v5))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_ite (Eo.__eo_eq (Eo.__eo_extract (__run_evaluate x_v2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1))) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.Term.Binary (1) (1))) (Eo.__eo_add (Eo.__eo_neg (Eo.__eo_ite (Eo.__eo_is_z (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.__eo_ite (Eo.__eo_is_neg (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))) (Eo.Term.Numeral (0)) (Eo.__eo_pow (Eo.Term.Numeral (2)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1))))) (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.int_pow2) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-1)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v2) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-2)))))) (Eo.__eo_to_z (Eo.__eo_extract (__run_evaluate x_v2) (Eo.Term.Numeral (0)) (Eo.__eo_add (__bv_bitwidth (__eo_typeof (__run_evaluate x_v2))) (Eo.Term.Numeral (-2))))))))
      | core.result.Result.Ok none => False
      | core.result.Result.Err _ => True ⦄div := by
  unfold more_114_eo__24run_5fevaluate
  have hG := Store.Grows.refl s33
  store_step with ih.eo__24run_5fevaluate s33 v5 _ hinv33 h64 (hG.rem hrem) h_v5 as ⟨v137, s34, hinv34, h_v137⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping hinv33 s33
  store_step with ih.eo__24eo_5ftypeof s34 v137 _ hinv34 h64 (hG.rem hrem) h_v137 as ⟨v138, s35, hinv35, h_v138⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v137 hinv34 s34 v137
  store_step with ih.eo__24bv_5fbitwidth s35 v138 _ hinv35 h64 (hG.rem hrem) h_v138 as ⟨v139, s36, hinv36, h_v139⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v138 hinv35 s35 v138
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s36 1#u32 (-1) (by rfl) hinv36 h64 as ⟨v140, s37, hinv37, h_v140⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v139 dropping hinv36 s36
  step as ⟨e_v141, he_v141⟩
  store_step with Store.builtin_spec_add s37 e_v141 (by rw [he_v141]; rfl) h_v139 h_v140 hinv37 h64 as ⟨v141, s38, hinv38, h_v141⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 dropping h_v139 h_v140 he_v141 hinv37 e_v141 s37 v139 v140
  store_step with ih.eo__24run_5fevaluate s38 v5 _ hinv38 h64 (hG.rem hrem) h_v5 as ⟨v142, s39, hinv39, h_v142⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping hinv38 s38
  store_step with ih.eo__24eo_5ftypeof s39 v142 _ hinv39 h64 (hG.rem hrem) h_v142 as ⟨v143, s40, hinv40, h_v143⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v142 hinv39 s39 v142
  store_step with ih.eo__24bv_5fbitwidth s40 v143 _ hinv40 h64 (hG.rem hrem) h_v143 as ⟨v144, s41, hinv41, h_v144⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v143 hinv40 s40 v143
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s41 1#u32 (-1) (by rfl) hinv41 h64 as ⟨v145, s42, hinv42, h_v145⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 h_v144 dropping hinv41 s41
  step as ⟨e_v146, he_v146⟩
  store_step with Store.builtin_spec_add s42 e_v146 (by rw [he_v146]; rfl) h_v144 h_v145 hinv42 h64 as ⟨v146, s43, hinv43, h_v146⟩ growing hG carrying h_v2 h_v5 h_v135 h_v136 h_v141 dropping h_v144 h_v145 he_v146 hinv42 e_v146 s42 v144 v145
  step as ⟨e_v147, he_v147⟩
  store_step with Store.builtin_spec_extract s43 e_v147 (by rw [he_v147]; rfl) h_v136 h_v141 h_v146 hinv43 h64 as ⟨v147, s44, hinv44, h_v147⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v136 h_v141 h_v146 he_v147 hinv43 e_v147 s43 v141 v146
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s44 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv44 h64 as ⟨v148, s45, hinv45, h_v148⟩ growing hG carrying h_v2 h_v5 h_v135 h_v147 dropping hinv44 s44
  step as ⟨e_v149, he_v149⟩
  store_step with Store.builtin_spec_eq s45 e_v149 (by rw [he_v149]; rfl) h_v147 h_v148 hinv45 h64 as ⟨v149, s46, hinv46, h_v149⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v147 h_v148 he_v149 hinv45 e_v149 s45 v147 v148
  have h_ite_v199 := (show if_107_eo__24run_5fevaluate s46 v149 v5 ⦃ r s' => s'.Inv ∧ s46.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_107_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s46
    rcases Store.boolean_value_term h_v149 with ⟨hx_150, hbv_150⟩ | ⟨hx_150, hbv_150⟩ | ⟨hx_150, hbv_150⟩
    · ite_branch hbv_150
      store_step with ih.eo__24run_5fevaluate s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v150, s47, hinv47, h_v150⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v149 v149
      store_step with ih.eo__24eo_5ftypeof s47 v150 _ hinv47 h64 (hG.rem hrem) h_v150 as ⟨v151, s48, hinv48, h_v151⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v150 v150
      store_step with ih.eo__24bv_5fbitwidth s48 v151 _ hinv48 h64 (hG.rem hrem) h_v151 as ⟨v152, s49, hinv49, h_v152⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v151 v151
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s49 1#u32 (-1) (by rfl) hinv49 h64 as ⟨v153, s50, hinv50, h_v153⟩ growing hG carrying h_v2 h_v5 h_v135 h_v152 dropping
      step as ⟨e_v154, he_v154⟩
      store_step with Store.builtin_spec_add s50 e_v154 (by rw [he_v154]; rfl) h_v152 h_v153 hinv50 h64 as ⟨v154, s51, hinv51, h_v154⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v152 h_v153 he_v154 e_v154 v152 v153
      step as ⟨e_v155, he_v155⟩
      store_step with Store.builtin_spec_is_z s51 e_v155 (by rw [he_v155]; rfl) h_v154 hinv51 h64 as ⟨v155, s52, hinv52, h_v155⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v154 he_v155 e_v155 v154
      have h_ite_v178 := (show if_105_eo__24run_5fevaluate s52 v155 v5 ⦃ r s' => s'.Inv ∧ s52.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_105_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s52
        rcases Store.boolean_value_term h_v155 with ⟨hx_156, hbv_156⟩ | ⟨hx_156, hbv_156⟩ | ⟨hx_156, hbv_156⟩
        · ite_branch hbv_156
          store_step with ih.eo__24run_5fevaluate s52 v5 _ hinv52 h64 (hG.rem hrem) h_v5 as ⟨v156, s53, hinv53, h_v156⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v155 v155
          store_step with ih.eo__24eo_5ftypeof s53 v156 _ hinv53 h64 (hG.rem hrem) h_v156 as ⟨v157, s54, hinv54, h_v157⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v156 v156
          store_step with ih.eo__24bv_5fbitwidth s54 v157 _ hinv54 h64 (hG.rem hrem) h_v157 as ⟨v158, s55, hinv55, h_v158⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v157 v157
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s55 1#u32 (-1) (by rfl) hinv55 h64 as ⟨v159, s56, hinv56, h_v159⟩ growing hG carrying h_v2 h_v5 h_v135 h_v158 dropping
          step as ⟨e_v160, he_v160⟩
          store_step with Store.builtin_spec_add s56 e_v160 (by rw [he_v160]; rfl) h_v158 h_v159 hinv56 h64 as ⟨v160, s57, hinv57, h_v160⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v158 h_v159 he_v160 e_v160 v158 v159
          step as ⟨e_v161, he_v161⟩
          store_step with Store.builtin_spec_is_neg s57 e_v161 (by rw [he_v161]; rfl) h_v160 hinv57 h64 as ⟨v161, s58, hinv58, h_v161⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v160 he_v161 e_v161 v160
          have h_ite_v170 := (show if_104_eo__24run_5fevaluate s58 v161 v5 ⦃ r s' => s'.Inv ∧ s58.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_104_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s58
            rcases Store.boolean_value_term h_v161 with ⟨hx_162, hbv_162⟩ | ⟨hx_162, hbv_162⟩ | ⟨hx_162, hbv_162⟩
            · ite_branch hbv_162
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s58 0#u32 (0) (by rfl) hinv58 h64 as ⟨v162, s59, hinv59, h_v162⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v161 v161
              ite_done hinv59 hG with (eo_ite_true_rep _ hx_162 h_v162)
            · ite_branch hbv_162
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s58 2#u32 (2) (by rfl) hinv58 h64 as ⟨v163, s59, hinv59, h_v163⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v161 v161
              store_step with ih.eo__24run_5fevaluate s59 v5 _ hinv59 h64 (hG.rem hrem) h_v5 as ⟨v164, s60, hinv60, h_v164⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping
              store_step with ih.eo__24eo_5ftypeof s60 v164 _ hinv60 h64 (hG.rem hrem) h_v164 as ⟨v165, s61, hinv61, h_v165⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v164 v164
              store_step with ih.eo__24bv_5fbitwidth s61 v165 _ hinv61 h64 (hG.rem hrem) h_v165 as ⟨v166, s62, hinv62, h_v166⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v165 v165
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s62 1#u32 (-1) (by rfl) hinv62 h64 as ⟨v167, s63, hinv63, h_v167⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 h_v166 dropping
              step as ⟨e_v168, he_v168⟩
              store_step with Store.builtin_spec_add s63 e_v168 (by rw [he_v168]; rfl) h_v166 h_v167 hinv63 h64 as ⟨v168, s64, hinv64, h_v168⟩ growing hG carrying h_v2 h_v5 h_v135 h_v163 dropping h_v166 h_v167 he_v168 e_v168 v166 v167
              step as ⟨e_v169, he_v169⟩
              store_step with Store.builtin_spec_pow s64 e_v169 (by rw [he_v169]; rfl) h_v163 h_v168 hinv64 h64 as ⟨v169, s65, hinv65, h_v169⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v163 h_v168 he_v169 e_v169 v163 v168
              ite_done hinv65 hG with (eo_ite_false_rep _ hx_162 h_v169)
            · ite_branch hbv_162
              ite_stuck hinv58 hG with hx_162)
          store_step with h_ite_v170 as ⟨v170, s59, hinv59, h_v170⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_ite_v170 h_v161 v161
          ite_done hinv59 hG with (eo_ite_true_rep _ hx_156 h_v170)
        · ite_branch hbv_156
          store_step with CtorSpec.eo_int_2epow2.constant s52 hinv52 h64 as ⟨v171, s53, hinv53, h_v171⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v155 v155
          store_step with ih.eo__24run_5fevaluate s53 v5 _ hinv53 h64 (hG.rem hrem) h_v5 as ⟨v172, s54, hinv54, h_v172⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping
          store_step with ih.eo__24eo_5ftypeof s54 v172 _ hinv54 h64 (hG.rem hrem) h_v172 as ⟨v173, s55, hinv55, h_v173⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v172 v172
          store_step with ih.eo__24bv_5fbitwidth s55 v173 _ hinv55 h64 (hG.rem hrem) h_v173 as ⟨v174, s56, hinv56, h_v174⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v173 v173
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s56 1#u32 (-1) (by rfl) hinv56 h64 as ⟨v175, s57, hinv57, h_v175⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 h_v174 dropping
          step as ⟨e_v176, he_v176⟩
          store_step with Store.builtin_spec_add s57 e_v176 (by rw [he_v176]; rfl) h_v174 h_v175 hinv57 h64 as ⟨v176, s58, hinv58, h_v176⟩ growing hG carrying h_v2 h_v5 h_v135 h_v171 dropping h_v174 h_v175 he_v176 e_v176 v174 v175
          store_step with Store.apply_mk_rep s58 v171 v176 _ _ hinv58 h64 h_v171 h_v176 as ⟨v177, s59, hinv59, h_v177⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v171 h_v176 v171 v176
          ite_done hinv59 hG with (eo_ite_false_rep _ hx_156 h_v177)
        · ite_branch hbv_156
          ite_stuck hinv52 hG with hx_156)
      store_step with h_ite_v178 as ⟨v178, s53, hinv53, h_v178⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_ite_v178 h_v155 v155
      step as ⟨e_v179, he_v179⟩
      store_step with Store.builtin_spec_neg s53 e_v179 (by rw [he_v179]; rfl) h_v178 hinv53 h64 as ⟨v179, s54, hinv54, h_v179⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v178 he_v179 e_v179 v178
      store_step with ih.eo__24run_5fevaluate s54 v5 _ hinv54 h64 (hG.rem hrem) h_v5 as ⟨v180, s55, hinv55, h_v180⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s55 0#u32 (0) (by rfl) hinv55 h64 as ⟨v181, s56, hinv56, h_v181⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 dropping
      store_step with ih.eo__24run_5fevaluate s56 v5 _ hinv56 h64 (hG.rem hrem) h_v5 as ⟨v182, s57, hinv57, h_v182⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping
      store_step with ih.eo__24eo_5ftypeof s57 v182 _ hinv57 h64 (hG.rem hrem) h_v182 as ⟨v183, s58, hinv58, h_v183⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v182 v182
      store_step with ih.eo__24bv_5fbitwidth s58 v183 _ hinv58 h64 (hG.rem hrem) h_v183 as ⟨v184, s59, hinv59, h_v184⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v183 v183
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s59 2#u32 (-2) (by rfl) hinv59 h64 as ⟨v185, s60, hinv60, h_v185⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 h_v184 dropping
      step as ⟨e_v186, he_v186⟩
      store_step with Store.builtin_spec_add s60 e_v186 (by rw [he_v186]; rfl) h_v184 h_v185 hinv60 h64 as ⟨v186, s61, hinv61, h_v186⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 h_v180 h_v181 dropping h_v184 h_v185 he_v186 e_v186 v184 v185
      step as ⟨e_v187, he_v187⟩
      store_step with Store.builtin_spec_extract s61 e_v187 (by rw [he_v187]; rfl) h_v180 h_v181 h_v186 hinv61 h64 as ⟨v187, s62, hinv62, h_v187⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping h_v180 h_v181 h_v186 he_v187 e_v187 v180 v181 v186
      step as ⟨e_v188, he_v188⟩
      store_step with Store.builtin_spec_to_z s62 e_v188 (by rw [he_v188]; rfl) h_v187 hinv62 h64 as ⟨v188, s63, hinv63, h_v188⟩ growing hG carrying h_v2 h_v5 h_v135 h_v179 dropping h_v187 he_v188 e_v188 v187
      step as ⟨e_v189, he_v189⟩
      store_step with Store.builtin_spec_add s63 e_v189 (by rw [he_v189]; rfl) h_v179 h_v188 hinv63 h64 as ⟨v189, s64, hinv64, h_v189⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v179 h_v188 he_v189 e_v189 v179 v188
      ite_done hinv64 hG with (eo_ite_true_rep _ hx_150 h_v189)
    · ite_branch hbv_150
      store_step with ih.eo__24run_5fevaluate s46 v5 _ hinv46 h64 (hG.rem hrem) h_v5 as ⟨v190, s47, hinv47, h_v190⟩ growing hG carrying h_v2 h_v5 h_v135 dropping h_v149 v149
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s47 0#u32 (0) (by rfl) hinv47 h64 as ⟨v191, s48, hinv48, h_v191⟩ growing hG carrying h_v2 h_v5 h_v135 h_v190 dropping
      store_step with ih.eo__24run_5fevaluate s48 v5 _ hinv48 h64 (hG.rem hrem) h_v5 as ⟨v192, s49, hinv49, h_v192⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v5 v5
      store_step with ih.eo__24eo_5ftypeof s49 v192 _ hinv49 h64 (hG.rem hrem) h_v192 as ⟨v193, s50, hinv50, h_v193⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v192 v192
      store_step with ih.eo__24bv_5fbitwidth s50 v193 _ hinv50 h64 (hG.rem hrem) h_v193 as ⟨v194, s51, hinv51, h_v194⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v193 v193
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s51 2#u32 (-2) (by rfl) hinv51 h64 as ⟨v195, s52, hinv52, h_v195⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 h_v194 dropping
      step as ⟨e_v196, he_v196⟩
      store_step with Store.builtin_spec_add s52 e_v196 (by rw [he_v196]; rfl) h_v194 h_v195 hinv52 h64 as ⟨v196, s53, hinv53, h_v196⟩ growing hG carrying h_v2 h_v135 h_v190 h_v191 dropping h_v194 h_v195 he_v196 e_v196 v194 v195
      step as ⟨e_v197, he_v197⟩
      store_step with Store.builtin_spec_extract s53 e_v197 (by rw [he_v197]; rfl) h_v190 h_v191 h_v196 hinv53 h64 as ⟨v197, s54, hinv54, h_v197⟩ growing hG carrying h_v2 h_v135 dropping h_v190 h_v191 h_v196 he_v197 e_v197 v190 v191 v196
      step as ⟨e_v198, he_v198⟩
      store_step with Store.builtin_spec_to_z s54 e_v198 (by rw [he_v198]; rfl) h_v197 hinv54 h64 as ⟨v198, s55, hinv55, h_v198⟩ growing hG carrying h_v2 h_v135 dropping h_v197 he_v198 e_v198 v197
      ite_done hinv55 hG with (eo_ite_false_rep _ hx_150 h_v198)
    · ite_branch hbv_150
      ite_stuck hinv46 hG with hx_150)
  store_step with h_ite_v199 as ⟨v199, s47, hinv47, h_v199⟩ growing hG carrying h_v2 h_v135 dropping h_ite_v199 h_v149 h_v5 hinv46 s46 v149 v5
  store_step with ih.eo__24run_5fevaluate s47 v2 _ hinv47 h64 (hG.rem hrem) h_v2 as ⟨v200, s48, hinv48, h_v200⟩ growing hG carrying h_v2 h_v135 h_v199 dropping hinv47 s47
  store_step with ih.eo__24run_5fevaluate s48 v2 _ hinv48 h64 (hG.rem hrem) h_v2 as ⟨v201, s49, hinv49, h_v201⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping hinv48 s48
  store_step with ih.eo__24eo_5ftypeof s49 v201 _ hinv49 h64 (hG.rem hrem) h_v201 as ⟨v202, s50, hinv50, h_v202⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v201 hinv49 s49 v201
  store_step with ih.eo__24bv_5fbitwidth s50 v202 _ hinv50 h64 (hG.rem hrem) h_v202 as ⟨v203, s51, hinv51, h_v203⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v202 hinv50 s50 v202
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s51 1#u32 (-1) (by rfl) hinv51 h64 as ⟨v204, s52, hinv52, h_v204⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v203 dropping hinv51 s51
  step as ⟨e_v205, he_v205⟩
  store_step with Store.builtin_spec_add s52 e_v205 (by rw [he_v205]; rfl) h_v203 h_v204 hinv52 h64 as ⟨v205, s53, hinv53, h_v205⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 dropping h_v203 h_v204 he_v205 hinv52 e_v205 s52 v203 v204
  store_step with ih.eo__24run_5fevaluate s53 v2 _ hinv53 h64 (hG.rem hrem) h_v2 as ⟨v206, s54, hinv54, h_v206⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping hinv53 s53
  store_step with ih.eo__24eo_5ftypeof s54 v206 _ hinv54 h64 (hG.rem hrem) h_v206 as ⟨v207, s55, hinv55, h_v207⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v206 hinv54 s54 v206
  store_step with ih.eo__24bv_5fbitwidth s55 v207 _ hinv55 h64 (hG.rem hrem) h_v207 as ⟨v208, s56, hinv56, h_v208⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v207 hinv55 s55 v207
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s56 1#u32 (-1) (by rfl) hinv56 h64 as ⟨v209, s57, hinv57, h_v209⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 h_v208 dropping hinv56 s56
  step as ⟨e_v210, he_v210⟩
  store_step with Store.builtin_spec_add s57 e_v210 (by rw [he_v210]; rfl) h_v208 h_v209 hinv57 h64 as ⟨v210, s58, hinv58, h_v210⟩ growing hG carrying h_v2 h_v135 h_v199 h_v200 h_v205 dropping h_v208 h_v209 he_v210 hinv57 e_v210 s57 v208 v209
  step as ⟨e_v211, he_v211⟩
  store_step with Store.builtin_spec_extract s58 e_v211 (by rw [he_v211]; rfl) h_v200 h_v205 h_v210 hinv58 h64 as ⟨v211, s59, hinv59, h_v211⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v200 h_v205 h_v210 he_v211 hinv58 e_v211 s58 v200 v205 v210
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s59 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv59 h64 as ⟨v212, s60, hinv60, h_v212⟩ growing hG carrying h_v2 h_v135 h_v199 h_v211 dropping hinv59 s59
  step as ⟨e_v213, he_v213⟩
  store_step with Store.builtin_spec_eq s60 e_v213 (by rw [he_v213]; rfl) h_v211 h_v212 hinv60 h64 as ⟨v213, s61, hinv61, h_v213⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v211 h_v212 he_v213 hinv60 e_v213 s60 v211 v212
  have h_ite_v263 := (show if_111_eo__24run_5fevaluate s61 v213 v2 ⦃ r s' => s'.Inv ∧ s61.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_111_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s61
    rcases Store.boolean_value_term h_v213 with ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩ | ⟨hx_214, hbv_214⟩
    · ite_branch hbv_214
      store_step with ih.eo__24run_5fevaluate s61 v2 _ hinv61 h64 (hG.rem hrem) h_v2 as ⟨v214, s62, hinv62, h_v214⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v213 v213
      store_step with ih.eo__24eo_5ftypeof s62 v214 _ hinv62 h64 (hG.rem hrem) h_v214 as ⟨v215, s63, hinv63, h_v215⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v214 v214
      store_step with ih.eo__24bv_5fbitwidth s63 v215 _ hinv63 h64 (hG.rem hrem) h_v215 as ⟨v216, s64, hinv64, h_v216⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v215 v215
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s64 1#u32 (-1) (by rfl) hinv64 h64 as ⟨v217, s65, hinv65, h_v217⟩ growing hG carrying h_v2 h_v135 h_v199 h_v216 dropping
      step as ⟨e_v218, he_v218⟩
      store_step with Store.builtin_spec_add s65 e_v218 (by rw [he_v218]; rfl) h_v216 h_v217 hinv65 h64 as ⟨v218, s66, hinv66, h_v218⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v216 h_v217 he_v218 e_v218 v216 v217
      step as ⟨e_v219, he_v219⟩
      store_step with Store.builtin_spec_is_z s66 e_v219 (by rw [he_v219]; rfl) h_v218 hinv66 h64 as ⟨v219, s67, hinv67, h_v219⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v218 he_v219 e_v219 v218
      have h_ite_v242 := (show if_109_eo__24run_5fevaluate s67 v219 v2 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_109_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s67
        rcases Store.boolean_value_term h_v219 with ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩ | ⟨hx_220, hbv_220⟩
        · ite_branch hbv_220
          store_step with ih.eo__24run_5fevaluate s67 v2 _ hinv67 h64 (hG.rem hrem) h_v2 as ⟨v220, s68, hinv68, h_v220⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v219 v219
          store_step with ih.eo__24eo_5ftypeof s68 v220 _ hinv68 h64 (hG.rem hrem) h_v220 as ⟨v221, s69, hinv69, h_v221⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v220 v220
          store_step with ih.eo__24bv_5fbitwidth s69 v221 _ hinv69 h64 (hG.rem hrem) h_v221 as ⟨v222, s70, hinv70, h_v222⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v221 v221
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s70 1#u32 (-1) (by rfl) hinv70 h64 as ⟨v223, s71, hinv71, h_v223⟩ growing hG carrying h_v2 h_v135 h_v199 h_v222 dropping
          step as ⟨e_v224, he_v224⟩
          store_step with Store.builtin_spec_add s71 e_v224 (by rw [he_v224]; rfl) h_v222 h_v223 hinv71 h64 as ⟨v224, s72, hinv72, h_v224⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v222 h_v223 he_v224 e_v224 v222 v223
          step as ⟨e_v225, he_v225⟩
          store_step with Store.builtin_spec_is_neg s72 e_v225 (by rw [he_v225]; rfl) h_v224 hinv72 h64 as ⟨v225, s73, hinv73, h_v225⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v224 he_v225 e_v225 v224
          have h_ite_v234 := (show if_108_eo__24run_5fevaluate s73 v225 v2 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_108_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s73
            rcases Store.boolean_value_term h_v225 with ⟨hx_226, hbv_226⟩ | ⟨hx_226, hbv_226⟩ | ⟨hx_226, hbv_226⟩
            · ite_branch hbv_226
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s73 0#u32 (0) (by rfl) hinv73 h64 as ⟨v226, s74, hinv74, h_v226⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v225 v225
              ite_done hinv74 hG with (eo_ite_true_rep _ hx_226 h_v226)
            · ite_branch hbv_226
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s73 2#u32 (2) (by rfl) hinv73 h64 as ⟨v227, s74, hinv74, h_v227⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v225 v225
              store_step with ih.eo__24run_5fevaluate s74 v2 _ hinv74 h64 (hG.rem hrem) h_v2 as ⟨v228, s75, hinv75, h_v228⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping
              store_step with ih.eo__24eo_5ftypeof s75 v228 _ hinv75 h64 (hG.rem hrem) h_v228 as ⟨v229, s76, hinv76, h_v229⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v228 v228
              store_step with ih.eo__24bv_5fbitwidth s76 v229 _ hinv76 h64 (hG.rem hrem) h_v229 as ⟨v230, s77, hinv77, h_v230⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v229 v229
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s77 1#u32 (-1) (by rfl) hinv77 h64 as ⟨v231, s78, hinv78, h_v231⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 h_v230 dropping
              step as ⟨e_v232, he_v232⟩
              store_step with Store.builtin_spec_add s78 e_v232 (by rw [he_v232]; rfl) h_v230 h_v231 hinv78 h64 as ⟨v232, s79, hinv79, h_v232⟩ growing hG carrying h_v2 h_v135 h_v199 h_v227 dropping h_v230 h_v231 he_v232 e_v232 v230 v231
              step as ⟨e_v233, he_v233⟩
              store_step with Store.builtin_spec_pow s79 e_v233 (by rw [he_v233]; rfl) h_v227 h_v232 hinv79 h64 as ⟨v233, s80, hinv80, h_v233⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v227 h_v232 he_v233 e_v233 v227 v232
              ite_done hinv80 hG with (eo_ite_false_rep _ hx_226 h_v233)
            · ite_branch hbv_226
              ite_stuck hinv73 hG with hx_226)
          store_step with h_ite_v234 as ⟨v234, s74, hinv74, h_v234⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_ite_v234 h_v225 v225
          ite_done hinv74 hG with (eo_ite_true_rep _ hx_220 h_v234)
        · ite_branch hbv_220
          store_step with CtorSpec.eo_int_2epow2.constant s67 hinv67 h64 as ⟨v235, s68, hinv68, h_v235⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v219 v219
          store_step with ih.eo__24run_5fevaluate s68 v2 _ hinv68 h64 (hG.rem hrem) h_v2 as ⟨v236, s69, hinv69, h_v236⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping
          store_step with ih.eo__24eo_5ftypeof s69 v236 _ hinv69 h64 (hG.rem hrem) h_v236 as ⟨v237, s70, hinv70, h_v237⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v236 v236
          store_step with ih.eo__24bv_5fbitwidth s70 v237 _ hinv70 h64 (hG.rem hrem) h_v237 as ⟨v238, s71, hinv71, h_v238⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v237 v237
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s71 1#u32 (-1) (by rfl) hinv71 h64 as ⟨v239, s72, hinv72, h_v239⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 h_v238 dropping
          step as ⟨e_v240, he_v240⟩
          store_step with Store.builtin_spec_add s72 e_v240 (by rw [he_v240]; rfl) h_v238 h_v239 hinv72 h64 as ⟨v240, s73, hinv73, h_v240⟩ growing hG carrying h_v2 h_v135 h_v199 h_v235 dropping h_v238 h_v239 he_v240 e_v240 v238 v239
          store_step with Store.apply_mk_rep s73 v235 v240 _ _ hinv73 h64 h_v235 h_v240 as ⟨v241, s74, hinv74, h_v241⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v235 h_v240 v235 v240
          ite_done hinv74 hG with (eo_ite_false_rep _ hx_220 h_v241)
        · ite_branch hbv_220
          ite_stuck hinv67 hG with hx_220)
      store_step with h_ite_v242 as ⟨v242, s68, hinv68, h_v242⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_ite_v242 h_v219 v219
      step as ⟨e_v243, he_v243⟩
      store_step with Store.builtin_spec_neg s68 e_v243 (by rw [he_v243]; rfl) h_v242 hinv68 h64 as ⟨v243, s69, hinv69, h_v243⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v242 he_v243 e_v243 v242
      store_step with ih.eo__24run_5fevaluate s69 v2 _ hinv69 h64 (hG.rem hrem) h_v2 as ⟨v244, s70, hinv70, h_v244⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s70 0#u32 (0) (by rfl) hinv70 h64 as ⟨v245, s71, hinv71, h_v245⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 dropping
      store_step with ih.eo__24run_5fevaluate s71 v2 _ hinv71 h64 (hG.rem hrem) h_v2 as ⟨v246, s72, hinv72, h_v246⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping hinv71 s71
      store_step with ih.eo__24eo_5ftypeof s72 v246 _ hinv72 h64 (hG.rem hrem) h_v246 as ⟨v247, s73, hinv73, h_v247⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v246 hinv72 s72 v246
      store_step with ih.eo__24bv_5fbitwidth s73 v247 _ hinv73 h64 (hG.rem hrem) h_v247 as ⟨v248, s74, hinv74, h_v248⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v247 hinv73 s73 v247
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s74 2#u32 (-2) (by rfl) hinv74 h64 as ⟨v249, s75, hinv75, h_v249⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 h_v248 dropping hinv74 s74
      step as ⟨e_v250, he_v250⟩
      store_step with Store.builtin_spec_add s75 e_v250 (by rw [he_v250]; rfl) h_v248 h_v249 hinv75 h64 as ⟨v250, s76, hinv76, h_v250⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 h_v244 h_v245 dropping h_v248 h_v249 he_v250 hinv75 e_v250 s75 v248 v249
      step as ⟨e_v251, he_v251⟩
      store_step with Store.builtin_spec_extract s76 e_v251 (by rw [he_v251]; rfl) h_v244 h_v245 h_v250 hinv76 h64 as ⟨v251, s77, hinv77, h_v251⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping h_v244 h_v245 h_v250 he_v251 hinv76 e_v251 s76 v244 v245 v250
      step as ⟨e_v252, he_v252⟩
      store_step with Store.builtin_spec_to_z s77 e_v252 (by rw [he_v252]; rfl) h_v251 hinv77 h64 as ⟨v252, s78, hinv78, h_v252⟩ growing hG carrying h_v2 h_v135 h_v199 h_v243 dropping h_v251 he_v252 hinv77 e_v252 s77 v251
      step as ⟨e_v253, he_v253⟩
      store_step with Store.builtin_spec_add s78 e_v253 (by rw [he_v253]; rfl) h_v243 h_v252 hinv78 h64 as ⟨v253, s79, hinv79, h_v253⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v243 h_v252 he_v253 hinv78 e_v253 s78 v243 v252
      ite_done hinv79 hG with (eo_ite_true_rep _ hx_214 h_v253)
    · ite_branch hbv_214
      store_step with ih.eo__24run_5fevaluate s61 v2 _ hinv61 h64 (hG.rem hrem) h_v2 as ⟨v254, s62, hinv62, h_v254⟩ growing hG carrying h_v2 h_v135 h_v199 dropping h_v213 v213
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s62 0#u32 (0) (by rfl) hinv62 h64 as ⟨v255, s63, hinv63, h_v255⟩ growing hG carrying h_v2 h_v135 h_v199 h_v254 dropping
      store_step with ih.eo__24run_5fevaluate s63 v2 _ hinv63 h64 (hG.rem hrem) h_v2 as ⟨v256, s64, hinv64, h_v256⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v2 v2
      store_step with ih.eo__24eo_5ftypeof s64 v256 _ hinv64 h64 (hG.rem hrem) h_v256 as ⟨v257, s65, hinv65, h_v257⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v256 v256
      store_step with ih.eo__24bv_5fbitwidth s65 v257 _ hinv65 h64 (hG.rem hrem) h_v257 as ⟨v258, s66, hinv66, h_v258⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v257 hinv65 s65 v257
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s66 2#u32 (-2) (by rfl) hinv66 h64 as ⟨v259, s67, hinv67, h_v259⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 h_v258 dropping hinv66 s66
      step as ⟨e_v260, he_v260⟩
      store_step with Store.builtin_spec_add s67 e_v260 (by rw [he_v260]; rfl) h_v258 h_v259 hinv67 h64 as ⟨v260, s68, hinv68, h_v260⟩ growing hG carrying h_v135 h_v199 h_v254 h_v255 dropping h_v258 h_v259 he_v260 hinv67 e_v260 s67 v258 v259
      step as ⟨e_v261, he_v261⟩
      store_step with Store.builtin_spec_extract s68 e_v261 (by rw [he_v261]; rfl) h_v254 h_v255 h_v260 hinv68 h64 as ⟨v261, s69, hinv69, h_v261⟩ growing hG carrying h_v135 h_v199 dropping h_v254 h_v255 h_v260 he_v261 hinv68 e_v261 s68 v254 v255 v260
      step as ⟨e_v262, he_v262⟩
      store_step with Store.builtin_spec_to_z s69 e_v262 (by rw [he_v262]; rfl) h_v261 hinv69 h64 as ⟨v262, s70, hinv70, h_v262⟩ growing hG carrying h_v135 h_v199 dropping h_v261 he_v262 hinv69 e_v262 s69 v261
      ite_done hinv70 hG with (eo_ite_false_rep _ hx_214 h_v262)
    · ite_branch hbv_214
      ite_stuck hinv61 hG with hx_214)
  store_step with h_ite_v263 as ⟨v263, s62, hinv62, h_v263⟩ growing hG carrying h_v135 h_v199 dropping h_ite_v263 h_v2 h_v213 hinv61 s61 v2 v213
  step as ⟨e_v264, he_v264⟩
  store_step with Store.builtin_spec_eq s62 e_v264 (by rw [he_v264]; rfl) h_v199 h_v263 hinv62 h64 as ⟨v264, s63, hinv63, h_v264⟩ growing hG carrying h_v135 dropping h_v199 h_v263 he_v264 hinv62 e_v264 s62 v199 v263
  step as ⟨e_v265, he_v265⟩
  store_step with Store.builtin_spec_or s63 e_v265 (by rw [he_v265]; rfl) h_v135 h_v264 hinv63 h64 as ⟨v265, s64, hinv64, h_v265⟩ growing hG carrying dropping h_v135 h_v264 he_v265 hinv63 e_v265 s63 v264
  tail_done hinv64 hG with h_v265

set_option maxHeartbeats 18000000 in
theorem case_66_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_66_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_66 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_66 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_66_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_66
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_66
  store_step with CtorSpec.eo_bvsge.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_66
  store_step with ih.eo__24run_5fevaluate s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24run_5fevaluate s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with ih.eo__24eo_5ftypeof s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v9 hinv4 s4 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v7 h_v10 dropping hinv5 s5
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_add s6 e_v12 (by rw [he_v12]; rfl) h_v10 h_v11 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v10 h_v11 he_v12 hinv6 e_v12 s6 v10 v11
  store_step with ih.eo__24run_5fevaluate s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping hinv7 s7
  store_step with ih.eo__24eo_5ftypeof s8 v13 _ hinv8 h64 (hG.rem hrem) h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v13 hinv8 s8 v13
  store_step with ih.eo__24bv_5fbitwidth s9 v14 _ hinv9 h64 (hG.rem hrem) h_v14 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v14 hinv9 s9 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s10 1#u32 (-1) (by rfl) hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 h_v15 dropping hinv10 s10
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_add s11 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv11 h64 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v7 h_v12 dropping h_v15 h_v16 he_v17 hinv11 e_v17 s11 v15 v16
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_extract s12 e_v18 (by rw [he_v18]; rfl) h_v7 h_v12 h_v17 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v12 h_v17 h_v7 he_v18 hinv12 e_v18 s12 v12 v17 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s13 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v18 dropping hinv13 s13
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_eq s14 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v19 he_v20 hinv14 e_v20 s14 v18 v19
  have h_ite_v70 := (show if_99_eo__24run_5fevaluate s15 v20 v5 ⦃ r s' => s'.Inv ∧ s15.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_99_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s15
    rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v5 _ hinv15 h64 (hG.rem hrem) h_v5 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      store_step with ih.eo__24eo_5ftypeof s16 v21 _ hinv16 h64 (hG.rem hrem) h_v21 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 dropping h_v21 v21
      store_step with ih.eo__24bv_5fbitwidth s17 v22 _ hinv17 h64 (hG.rem hrem) h_v22 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v22 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s18 1#u32 (-1) (by rfl) hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      step as ⟨e_v25, he_v25⟩
      store_step with Store.builtin_spec_add s19 e_v25 (by rw [he_v25]; rfl) h_v23 h_v24 hinv19 h64 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 he_v25 e_v25 v23 v24
      step as ⟨e_v26, he_v26⟩
      store_step with Store.builtin_spec_is_z s20 e_v26 (by rw [he_v26]; rfl) h_v25 hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 he_v26 e_v26 v25
      have h_ite_v49 := (show if_97_eo__24run_5fevaluate s21 v26 v5 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_97_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s21
        rcases Store.boolean_value_term h_v26 with ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩ | ⟨hx_27, hbv_27⟩
        · ite_branch hbv_27
          store_step with ih.eo__24run_5fevaluate s21 v5 _ hinv21 h64 (hG.rem hrem) h_v5 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24eo_5ftypeof s22 v27 _ hinv22 h64 (hG.rem hrem) h_v27 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 dropping h_v27 v27
          store_step with ih.eo__24bv_5fbitwidth s23 v28 _ hinv23 h64 (hG.rem hrem) h_v28 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 dropping h_v28 v28
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s24 1#u32 (-1) (by rfl) hinv24 h64 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v29 dropping
          step as ⟨e_v31, he_v31⟩
          store_step with Store.builtin_spec_add s25 e_v31 (by rw [he_v31]; rfl) h_v29 h_v30 hinv25 h64 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 dropping h_v29 h_v30 he_v31 e_v31 v29 v30
          step as ⟨e_v32, he_v32⟩
          store_step with Store.builtin_spec_is_neg s26 e_v32 (by rw [he_v32]; rfl) h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 dropping h_v31 he_v32 e_v32 v31
          have h_ite_v41 := (show if_96_eo__24run_5fevaluate s27 v32 v5 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_96_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s27
            rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              ite_done hinv28 hG with (eo_ite_true_rep _ hx_33 h_v33)
            · ite_branch hbv_33
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s27 2#u32 (2) (by rfl) hinv27 h64 as ⟨v34, s28, hinv28, h_v34⟩ growing hG carrying h_v2 h_v5 dropping h_v32 v32
              store_step with ih.eo__24run_5fevaluate s28 v5 _ hinv28 h64 (hG.rem hrem) h_v5 as ⟨v35, s29, hinv29, h_v35⟩ growing hG carrying h_v2 h_v5 h_v34 dropping
              store_step with ih.eo__24eo_5ftypeof s29 v35 _ hinv29 h64 (hG.rem hrem) h_v35 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v35 v35
              store_step with ih.eo__24bv_5fbitwidth s30 v36 _ hinv30 h64 (hG.rem hrem) h_v36 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v36 v36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s31 1#u32 (-1) (by rfl) hinv31 h64 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v5 h_v34 h_v37 dropping
              step as ⟨e_v39, he_v39⟩
              store_step with Store.builtin_spec_add s32 e_v39 (by rw [he_v39]; rfl) h_v37 h_v38 hinv32 h64 as ⟨v39, s33, hinv33, h_v39⟩ growing hG carrying h_v2 h_v5 h_v34 dropping h_v37 h_v38 he_v39 e_v39 v37 v38
              step as ⟨e_v40, he_v40⟩
              store_step with Store.builtin_spec_pow s33 e_v40 (by rw [he_v40]; rfl) h_v34 h_v39 hinv33 h64 as ⟨v40, s34, hinv34, h_v40⟩ growing hG carrying h_v2 h_v5 dropping h_v34 h_v39 he_v40 e_v40 v34 v39
              ite_done hinv34 hG with (eo_ite_false_rep _ hx_33 h_v40)
            · ite_branch hbv_33
              ite_stuck hinv27 hG with hx_33)
          store_step with h_ite_v41 as ⟨v41, s28, hinv28, h_v41⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v41 h_v32 v32
          ite_done hinv28 hG with (eo_ite_true_rep _ hx_27 h_v41)
        · ite_branch hbv_27
          store_step with CtorSpec.eo_int_2epow2.constant s21 hinv21 h64 as ⟨v42, s22, hinv22, h_v42⟩ growing hG carrying h_v2 h_v5 dropping h_v26 v26
          store_step with ih.eo__24run_5fevaluate s22 v5 _ hinv22 h64 (hG.rem hrem) h_v5 as ⟨v43, s23, hinv23, h_v43⟩ growing hG carrying h_v2 h_v5 h_v42 dropping
          store_step with ih.eo__24eo_5ftypeof s23 v43 _ hinv23 h64 (hG.rem hrem) h_v43 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v43 v43
          store_step with ih.eo__24bv_5fbitwidth s24 v44 _ hinv24 h64 (hG.rem hrem) h_v44 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v44 v44
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v46, s26, hinv26, h_v46⟩ growing hG carrying h_v2 h_v5 h_v42 h_v45 dropping
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_add s26 e_v47 (by rw [he_v47]; rfl) h_v45 h_v46 hinv26 h64 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 h_v42 dropping h_v45 h_v46 he_v47 e_v47 v45 v46
          store_step with Store.apply_mk_rep s27 v42 v47 _ _ hinv27 h64 h_v42 h_v47 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v5 dropping h_v42 h_v47 v42 v47
          ite_done hinv28 hG with (eo_ite_false_rep _ hx_27 h_v48)
        · ite_branch hbv_27
          ite_stuck hinv21 hG with hx_27)
      store_step with h_ite_v49 as ⟨v49, s22, hinv22, h_v49⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v49 h_v26 v26
      step as ⟨e_v50, he_v50⟩
      store_step with Store.builtin_spec_neg s22 e_v50 (by rw [he_v50]; rfl) h_v49 hinv22 h64 as ⟨v50, s23, hinv23, h_v50⟩ growing hG carrying h_v2 h_v5 dropping h_v49 he_v50 e_v50 v49
      store_step with ih.eo__24run_5fevaluate s23 v5 _ hinv23 h64 (hG.rem hrem) h_v5 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v50 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 dropping
      store_step with ih.eo__24run_5fevaluate s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping
      store_step with ih.eo__24eo_5ftypeof s26 v53 _ hinv26 h64 (hG.rem hrem) h_v53 as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v53 v53
      store_step with ih.eo__24bv_5fbitwidth s27 v54 _ hinv27 h64 (hG.rem hrem) h_v54 as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v54 v54
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s28 2#u32 (-2) (by rfl) hinv28 h64 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 h_v55 dropping
      step as ⟨e_v57, he_v57⟩
      store_step with Store.builtin_spec_add s29 e_v57 (by rw [he_v57]; rfl) h_v55 h_v56 hinv29 h64 as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v50 h_v51 h_v52 dropping h_v55 h_v56 he_v57 e_v57 v55 v56
      step as ⟨e_v58, he_v58⟩
      store_step with Store.builtin_spec_extract s30 e_v58 (by rw [he_v58]; rfl) h_v51 h_v52 h_v57 hinv30 h64 as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v51 h_v52 h_v57 he_v58 e_v58 v51 v52 v57
      step as ⟨e_v59, he_v59⟩
      store_step with Store.builtin_spec_to_z s31 e_v59 (by rw [he_v59]; rfl) h_v58 hinv31 h64 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v50 dropping h_v58 he_v59 e_v59 v58
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_add s32 e_v60 (by rw [he_v60]; rfl) h_v50 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 dropping h_v50 h_v59 he_v60 e_v60 v50 v59
      ite_done hinv33 hG with (eo_ite_true_rep _ hx_21 h_v60)
    · ite_branch hbv_21
      store_step with ih.eo__24run_5fevaluate s15 v5 _ hinv15 h64 (hG.rem hrem) h_v5 as ⟨v61, s16, hinv16, h_v61⟩ growing hG carrying h_v2 h_v5 dropping h_v20 v20
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v62, s17, hinv17, h_v62⟩ growing hG carrying h_v2 h_v5 h_v61 dropping
      store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping
      store_step with ih.eo__24eo_5ftypeof s18 v63 _ hinv18 h64 (hG.rem hrem) h_v63 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v63 v63
      store_step with ih.eo__24bv_5fbitwidth s19 v64 _ hinv19 h64 (hG.rem hrem) h_v64 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v64 v64
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s20 2#u32 (-2) (by rfl) hinv20 h64 as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 h_v65 dropping
      step as ⟨e_v67, he_v67⟩
      store_step with Store.builtin_spec_add s21 e_v67 (by rw [he_v67]; rfl) h_v65 h_v66 hinv21 h64 as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v2 h_v5 h_v61 h_v62 dropping h_v65 h_v66 he_v67 e_v67 v65 v66
      step as ⟨e_v68, he_v68⟩
      store_step with Store.builtin_spec_extract s22 e_v68 (by rw [he_v68]; rfl) h_v61 h_v62 h_v67 hinv22 h64 as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v2 h_v5 dropping h_v61 h_v62 h_v67 he_v68 e_v68 v61 v62 v67
      step as ⟨e_v69, he_v69⟩
      store_step with Store.builtin_spec_to_z s23 e_v69 (by rw [he_v69]; rfl) h_v68 hinv23 h64 as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying h_v2 h_v5 dropping h_v68 he_v69 e_v69 v68
      ite_done hinv24 hG with (eo_ite_false_rep _ hx_21 h_v69)
    · ite_branch hbv_21
      ite_stuck hinv15 hG with hx_21)
  store_step with h_ite_v70 as ⟨v70, s16, hinv16, h_v70⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v70 h_v20 hinv15 s15 v20
  store_step with ih.eo__24run_5fevaluate s16 v2 _ hinv16 h64 (hG.rem hrem) h_v2 as ⟨v71, s17, hinv17, h_v71⟩ growing hG carrying h_v2 h_v5 h_v70 dropping hinv16 s16
  store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v72, s18, hinv18, h_v72⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping hinv17 s17
  store_step with ih.eo__24eo_5ftypeof s18 v72 _ hinv18 h64 (hG.rem hrem) h_v72 as ⟨v73, s19, hinv19, h_v73⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v72 hinv18 s18 v72
  store_step with ih.eo__24bv_5fbitwidth s19 v73 _ hinv19 h64 (hG.rem hrem) h_v73 as ⟨v74, s20, hinv20, h_v74⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v73 hinv19 s19 v73
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v75, s21, hinv21, h_v75⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v74 dropping hinv20 s20
  step as ⟨e_v76, he_v76⟩
  store_step with Store.builtin_spec_add s21 e_v76 (by rw [he_v76]; rfl) h_v74 h_v75 hinv21 h64 as ⟨v76, s22, hinv22, h_v76⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 dropping h_v74 h_v75 he_v76 hinv21 e_v76 s21 v74 v75
  store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v77, s23, hinv23, h_v77⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping hinv22 s22
  store_step with ih.eo__24eo_5ftypeof s23 v77 _ hinv23 h64 (hG.rem hrem) h_v77 as ⟨v78, s24, hinv24, h_v78⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v77 hinv23 s23 v77
  store_step with ih.eo__24bv_5fbitwidth s24 v78 _ hinv24 h64 (hG.rem hrem) h_v78 as ⟨v79, s25, hinv25, h_v79⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v78 hinv24 s24 v78
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s25 1#u32 (-1) (by rfl) hinv25 h64 as ⟨v80, s26, hinv26, h_v80⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 h_v79 dropping hinv25 s25
  step as ⟨e_v81, he_v81⟩
  store_step with Store.builtin_spec_add s26 e_v81 (by rw [he_v81]; rfl) h_v79 h_v80 hinv26 h64 as ⟨v81, s27, hinv27, h_v81⟩ growing hG carrying h_v2 h_v5 h_v70 h_v71 h_v76 dropping h_v79 h_v80 he_v81 hinv26 e_v81 s26 v79 v80
  step as ⟨e_v82, he_v82⟩
  store_step with Store.builtin_spec_extract s27 e_v82 (by rw [he_v82]; rfl) h_v71 h_v76 h_v81 hinv27 h64 as ⟨v82, s28, hinv28, h_v82⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v71 h_v76 h_v81 he_v82 hinv27 e_v82 s27 v71 v76 v81
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s28 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv28 h64 as ⟨v83, s29, hinv29, h_v83⟩ growing hG carrying h_v2 h_v5 h_v70 h_v82 dropping hinv28 s28
  step as ⟨e_v84, he_v84⟩
  store_step with Store.builtin_spec_eq s29 e_v84 (by rw [he_v84]; rfl) h_v82 h_v83 hinv29 h64 as ⟨v84, s30, hinv30, h_v84⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v82 h_v83 he_v84 hinv29 e_v84 s29 v82 v83
  have h_ite_v134 := (show if_103_eo__24run_5fevaluate s30 v84 v2 ⦃ r s' => s'.Inv ∧ s30.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_103_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s30
    rcases Store.boolean_value_term h_v84 with ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩ | ⟨hx_85, hbv_85⟩
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v2 _ hinv30 h64 (hG.rem hrem) h_v2 as ⟨v85, s31, hinv31, h_v85⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v84 v84
      store_step with ih.eo__24eo_5ftypeof s31 v85 _ hinv31 h64 (hG.rem hrem) h_v85 as ⟨v86, s32, hinv32, h_v86⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v85 v85
      store_step with ih.eo__24bv_5fbitwidth s32 v86 _ hinv32 h64 (hG.rem hrem) h_v86 as ⟨v87, s33, hinv33, h_v87⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v86 v86
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s33 1#u32 (-1) (by rfl) hinv33 h64 as ⟨v88, s34, hinv34, h_v88⟩ growing hG carrying h_v2 h_v5 h_v70 h_v87 dropping
      step as ⟨e_v89, he_v89⟩
      store_step with Store.builtin_spec_add s34 e_v89 (by rw [he_v89]; rfl) h_v87 h_v88 hinv34 h64 as ⟨v89, s35, hinv35, h_v89⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v87 h_v88 he_v89 e_v89 v87 v88
      step as ⟨e_v90, he_v90⟩
      store_step with Store.builtin_spec_is_z s35 e_v90 (by rw [he_v90]; rfl) h_v89 hinv35 h64 as ⟨v90, s36, hinv36, h_v90⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v89 he_v90 e_v90 v89
      have h_ite_v113 := (show if_101_eo__24run_5fevaluate s36 v90 v2 ⦃ r s' => s'.Inv ∧ s36.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_101_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s36
        rcases Store.boolean_value_term h_v90 with ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩ | ⟨hx_91, hbv_91⟩
        · ite_branch hbv_91
          store_step with ih.eo__24run_5fevaluate s36 v2 _ hinv36 h64 (hG.rem hrem) h_v2 as ⟨v91, s37, hinv37, h_v91⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24eo_5ftypeof s37 v91 _ hinv37 h64 (hG.rem hrem) h_v91 as ⟨v92, s38, hinv38, h_v92⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v91 v91
          store_step with ih.eo__24bv_5fbitwidth s38 v92 _ hinv38 h64 (hG.rem hrem) h_v92 as ⟨v93, s39, hinv39, h_v93⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v92 v92
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s39 1#u32 (-1) (by rfl) hinv39 h64 as ⟨v94, s40, hinv40, h_v94⟩ growing hG carrying h_v2 h_v5 h_v70 h_v93 dropping
          step as ⟨e_v95, he_v95⟩
          store_step with Store.builtin_spec_add s40 e_v95 (by rw [he_v95]; rfl) h_v93 h_v94 hinv40 h64 as ⟨v95, s41, hinv41, h_v95⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v93 h_v94 he_v95 e_v95 v93 v94
          step as ⟨e_v96, he_v96⟩
          store_step with Store.builtin_spec_is_neg s41 e_v96 (by rw [he_v96]; rfl) h_v95 hinv41 h64 as ⟨v96, s42, hinv42, h_v96⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v95 he_v96 e_v96 v95
          have h_ite_v105 := (show if_100_eo__24run_5fevaluate s42 v96 v2 ⦃ r s' => s'.Inv ∧ s42.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_100_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s42
            rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 0#u32 (0) (by rfl) hinv42 h64 as ⟨v97, s43, hinv43, h_v97⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v96 v96
              ite_done hinv43 hG with (eo_ite_true_rep _ hx_97 h_v97)
            · ite_branch hbv_97
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s42 2#u32 (2) (by rfl) hinv42 h64 as ⟨v98, s43, hinv43, h_v98⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v96 v96
              store_step with ih.eo__24run_5fevaluate s43 v2 _ hinv43 h64 (hG.rem hrem) h_v2 as ⟨v99, s44, hinv44, h_v99⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping
              store_step with ih.eo__24eo_5ftypeof s44 v99 _ hinv44 h64 (hG.rem hrem) h_v99 as ⟨v100, s45, hinv45, h_v100⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v99 v99
              store_step with ih.eo__24bv_5fbitwidth s45 v100 _ hinv45 h64 (hG.rem hrem) h_v100 as ⟨v101, s46, hinv46, h_v101⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v100 v100
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s46 1#u32 (-1) (by rfl) hinv46 h64 as ⟨v102, s47, hinv47, h_v102⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 h_v101 dropping
              step as ⟨e_v103, he_v103⟩
              store_step with Store.builtin_spec_add s47 e_v103 (by rw [he_v103]; rfl) h_v101 h_v102 hinv47 h64 as ⟨v103, s48, hinv48, h_v103⟩ growing hG carrying h_v2 h_v5 h_v70 h_v98 dropping h_v101 h_v102 he_v103 e_v103 v101 v102
              step as ⟨e_v104, he_v104⟩
              store_step with Store.builtin_spec_pow s48 e_v104 (by rw [he_v104]; rfl) h_v98 h_v103 hinv48 h64 as ⟨v104, s49, hinv49, h_v104⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v103 h_v98 he_v104 e_v104 v103 v98
              ite_done hinv49 hG with (eo_ite_false_rep _ hx_97 h_v104)
            · ite_branch hbv_97
              ite_stuck hinv42 hG with hx_97)
          store_step with h_ite_v105 as ⟨v105, s43, hinv43, h_v105⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v105 h_v96 v96
          ite_done hinv43 hG with (eo_ite_true_rep _ hx_91 h_v105)
        · ite_branch hbv_91
          store_step with CtorSpec.eo_int_2epow2.constant s36 hinv36 h64 as ⟨v106, s37, hinv37, h_v106⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v90 v90
          store_step with ih.eo__24run_5fevaluate s37 v2 _ hinv37 h64 (hG.rem hrem) h_v2 as ⟨v107, s38, hinv38, h_v107⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping
          store_step with ih.eo__24eo_5ftypeof s38 v107 _ hinv38 h64 (hG.rem hrem) h_v107 as ⟨v108, s39, hinv39, h_v108⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v107 v107
          store_step with ih.eo__24bv_5fbitwidth s39 v108 _ hinv39 h64 (hG.rem hrem) h_v108 as ⟨v109, s40, hinv40, h_v109⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v108 v108
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s40 1#u32 (-1) (by rfl) hinv40 h64 as ⟨v110, s41, hinv41, h_v110⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 h_v109 dropping
          step as ⟨e_v111, he_v111⟩
          store_step with Store.builtin_spec_add s41 e_v111 (by rw [he_v111]; rfl) h_v109 h_v110 hinv41 h64 as ⟨v111, s42, hinv42, h_v111⟩ growing hG carrying h_v2 h_v5 h_v70 h_v106 dropping h_v109 h_v110 he_v111 e_v111 v109 v110
          store_step with Store.apply_mk_rep s42 v106 v111 _ _ hinv42 h64 h_v106 h_v111 as ⟨v112, s43, hinv43, h_v112⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v106 h_v111 v106 v111
          ite_done hinv43 hG with (eo_ite_false_rep _ hx_91 h_v112)
        · ite_branch hbv_91
          ite_stuck hinv36 hG with hx_91)
      store_step with h_ite_v113 as ⟨v113, s37, hinv37, h_v113⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v113 h_v90 v90
      step as ⟨e_v114, he_v114⟩
      store_step with Store.builtin_spec_neg s37 e_v114 (by rw [he_v114]; rfl) h_v113 hinv37 h64 as ⟨v114, s38, hinv38, h_v114⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v113 he_v114 e_v114 v113
      store_step with ih.eo__24run_5fevaluate s38 v2 _ hinv38 h64 (hG.rem hrem) h_v2 as ⟨v115, s39, hinv39, h_v115⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s39 0#u32 (0) (by rfl) hinv39 h64 as ⟨v116, s40, hinv40, h_v116⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 dropping
      store_step with ih.eo__24run_5fevaluate s40 v2 _ hinv40 h64 (hG.rem hrem) h_v2 as ⟨v117, s41, hinv41, h_v117⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping hinv40 s40
      store_step with ih.eo__24eo_5ftypeof s41 v117 _ hinv41 h64 (hG.rem hrem) h_v117 as ⟨v118, s42, hinv42, h_v118⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v117 hinv41 s41 v117
      store_step with ih.eo__24bv_5fbitwidth s42 v118 _ hinv42 h64 (hG.rem hrem) h_v118 as ⟨v119, s43, hinv43, h_v119⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v118 hinv42 s42 v118
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s43 2#u32 (-2) (by rfl) hinv43 h64 as ⟨v120, s44, hinv44, h_v120⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 h_v119 dropping hinv43 s43
      step as ⟨e_v121, he_v121⟩
      store_step with Store.builtin_spec_add s44 e_v121 (by rw [he_v121]; rfl) h_v119 h_v120 hinv44 h64 as ⟨v121, s45, hinv45, h_v121⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 h_v115 h_v116 dropping h_v119 h_v120 he_v121 hinv44 e_v121 s44 v119 v120
      step as ⟨e_v122, he_v122⟩
      store_step with Store.builtin_spec_extract s45 e_v122 (by rw [he_v122]; rfl) h_v115 h_v116 h_v121 hinv45 h64 as ⟨v122, s46, hinv46, h_v122⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping h_v115 h_v116 h_v121 he_v122 hinv45 e_v122 s45 v115 v116 v121
      step as ⟨e_v123, he_v123⟩
      store_step with Store.builtin_spec_to_z s46 e_v123 (by rw [he_v123]; rfl) h_v122 hinv46 h64 as ⟨v123, s47, hinv47, h_v123⟩ growing hG carrying h_v2 h_v5 h_v70 h_v114 dropping h_v122 he_v123 hinv46 e_v123 s46 v122
      step as ⟨e_v124, he_v124⟩
      store_step with Store.builtin_spec_add s47 e_v124 (by rw [he_v124]; rfl) h_v114 h_v123 hinv47 h64 as ⟨v124, s48, hinv48, h_v124⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v114 h_v123 he_v124 hinv47 e_v124 s47 v114 v123
      ite_done hinv48 hG with (eo_ite_true_rep _ hx_85 h_v124)
    · ite_branch hbv_85
      store_step with ih.eo__24run_5fevaluate s30 v2 _ hinv30 h64 (hG.rem hrem) h_v2 as ⟨v125, s31, hinv31, h_v125⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v84 v84
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v126, s32, hinv32, h_v126⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 dropping
      store_step with ih.eo__24run_5fevaluate s32 v2 _ hinv32 h64 (hG.rem hrem) h_v2 as ⟨v127, s33, hinv33, h_v127⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping
      store_step with ih.eo__24eo_5ftypeof s33 v127 _ hinv33 h64 (hG.rem hrem) h_v127 as ⟨v128, s34, hinv34, h_v128⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v127 v127
      store_step with ih.eo__24bv_5fbitwidth s34 v128 _ hinv34 h64 (hG.rem hrem) h_v128 as ⟨v129, s35, hinv35, h_v129⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v128 hinv34 s34 v128
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s35 2#u32 (-2) (by rfl) hinv35 h64 as ⟨v130, s36, hinv36, h_v130⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 h_v129 dropping hinv35 s35
      step as ⟨e_v131, he_v131⟩
      store_step with Store.builtin_spec_add s36 e_v131 (by rw [he_v131]; rfl) h_v129 h_v130 hinv36 h64 as ⟨v131, s37, hinv37, h_v131⟩ growing hG carrying h_v2 h_v5 h_v70 h_v125 h_v126 dropping h_v129 h_v130 he_v131 hinv36 e_v131 s36 v129 v130
      step as ⟨e_v132, he_v132⟩
      store_step with Store.builtin_spec_extract s37 e_v132 (by rw [he_v132]; rfl) h_v125 h_v126 h_v131 hinv37 h64 as ⟨v132, s38, hinv38, h_v132⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v125 h_v126 h_v131 he_v132 hinv37 e_v132 s37 v125 v126 v131
      step as ⟨e_v133, he_v133⟩
      store_step with Store.builtin_spec_to_z s38 e_v133 (by rw [he_v133]; rfl) h_v132 hinv38 h64 as ⟨v133, s39, hinv39, h_v133⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_v132 he_v133 hinv38 e_v133 s38 v132
      ite_done hinv39 hG with (eo_ite_false_rep _ hx_85 h_v133)
    · ite_branch hbv_85
      ite_stuck hinv30 hG with hx_85)
  store_step with h_ite_v134 as ⟨v134, s31, hinv31, h_v134⟩ growing hG carrying h_v2 h_v5 h_v70 dropping h_ite_v134 h_v84 hinv30 s30 v84
  step as ⟨e_v135, he_v135⟩
  store_step with Store.builtin_spec_gt s31 e_v135 (by rw [he_v135]; rfl) h_v70 h_v134 hinv31 h64 as ⟨v135, s32, hinv32, h_v135⟩ growing hG carrying h_v2 h_v5 dropping h_v134 h_v70 he_v135 hinv31 e_v135 s31 v134 v70
  store_step with ih.eo__24run_5fevaluate s32 v5 _ hinv32 h64 (hG.rem hrem) h_v5 as ⟨v136, s33, hinv33, h_v136⟩ growing hG carrying h_v2 h_v5 h_v135 dropping hinv32 s32
  tail_step_some with case_66_eo__24run_5fevaluate_more_114 n ih s33 v5 v136 v2 v135 hinv33 h64 (hG.rem hrem) h_v5 h_v136 h_v2 h_v135 hn_v5 hn_v2 unfolding more_114_eo__24run_5fevaluate as ⟨v265, s64, hinv64, h_v265⟩ growing hG
  case_done hinv64 hG with h_v265 in EoCases.__run_evaluate.case_66 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 66 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_66_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_66_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_66 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_66 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_66_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsge as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsge) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_66
  · simp only [ite_true]
    exact case_66_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_67_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_67_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_67 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_67 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_67_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_67
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_67
  store_step with CtorSpec.eo_bvshl.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_67
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  have h_ite_v39 := (show if_119_eo__24run_5fevaluate s6 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_119_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 v12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_to_bin s9 e_v15 (by rw [he_v15]; rfl) h_v13 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v13 h_v14 he_v15 e_v15 v13 v14
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_12 h_v15)
    · ite_branch hbv_12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24bv_5fbitwidth s7 v16 _ hinv7 h64 (hG.rem hrem) h_v16 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 h_v5 dropping h_v16 v16
      store_step with ih.eo__24run_5fevaluate s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_v2 h_v17 dropping h_v5 hinv8 s8 v5
      step as ⟨e_v19, he_v19⟩
      store_step with Store.builtin_spec_to_z s9 e_v19 (by rw [he_v19]; rfl) h_v18 hinv9 h64 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v2 h_v17 dropping h_v18 he_v19 hinv9 e_v19 s9 v18
      store_step with ih.eo__24run_5fevaluate s10 v2 _ hinv10 h64 (hG.rem hrem) h_v2 as ⟨v20, s11, hinv11, h_v20⟩ growing hG carrying h_v2 h_v17 h_v19 dropping hinv10 s10
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_to_z s11 e_v21 (by rw [he_v21]; rfl) h_v20 hinv11 h64 as ⟨v21, s12, hinv12, h_v21⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v20 he_v21 hinv11 e_v21 s11 v20
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_is_z s12 e_v22 (by rw [he_v22]; rfl) h_v21 hinv12 h64 as ⟨v22, s13, hinv13, h_v22⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v21 he_v22 hinv12 e_v22 s12 v21
      have h_ite_v36 := (show if_118_eo__24run_5fevaluate s13 v22 v2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_118_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s13
        rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
        · ite_branch hbv_23
          store_step with ih.eo__24run_5fevaluate s13 v2 _ hinv13 h64 (hG.rem hrem) h_v2 as ⟨v23, s14, hinv14, h_v23⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v22 v22
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_to_z s14 e_v24 (by rw [he_v24]; rfl) h_v23 hinv14 h64 as ⟨v24, s15, hinv15, h_v24⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v23 he_v24 e_v24 v23
          step as ⟨e_v25, he_v25⟩
          store_step with Store.builtin_spec_is_neg s15 e_v25 (by rw [he_v25]; rfl) h_v24 hinv15 h64 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v24 he_v25 e_v25 v24
          have h_ite_v31 := (show if_117_eo__24run_5fevaluate s16 v25 v2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_117_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s16
            rcases Store.boolean_value_term h_v25 with ⟨hx_26, hbv_26⟩ | ⟨hx_26, hbv_26⟩ | ⟨hx_26, hbv_26⟩
            · ite_branch hbv_26
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v25 v25
              ite_done hinv17 hG with (eo_ite_true_rep _ hx_26 h_v26)
            · ite_branch hbv_26
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s16 2#u32 (2) (by rfl) hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v25 v25
              store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v2 h_v17 h_v19 h_v27 dropping
              step as ⟨e_v29, he_v29⟩
              store_step with Store.builtin_spec_to_z s18 e_v29 (by rw [he_v29]; rfl) h_v28 hinv18 h64 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v2 h_v17 h_v19 h_v27 dropping h_v28 he_v29 hinv18 e_v29 s18 v28
              step as ⟨e_v30, he_v30⟩
              store_step with Store.builtin_spec_pow s19 e_v30 (by rw [he_v30]; rfl) h_v27 h_v29 hinv19 h64 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v27 h_v29 he_v30 hinv19 e_v30 s19 v27 v29
              ite_done hinv20 hG with (eo_ite_false_rep _ hx_26 h_v30)
            · ite_branch hbv_26
              ite_stuck hinv16 hG with hx_26)
          store_step with h_ite_v31 as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_ite_v31 h_v25 v25
          ite_done hinv17 hG with (eo_ite_true_rep _ hx_23 h_v31)
        · ite_branch hbv_23
          store_step with CtorSpec.eo_int_2epow2.constant s13 hinv13 h64 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v22 v22
          store_step with ih.eo__24run_5fevaluate s14 v2 _ hinv14 h64 (hG.rem hrem) h_v2 as ⟨v33, s15, hinv15, h_v33⟩ growing hG carrying h_v17 h_v19 h_v32 dropping h_v2 v2
          step as ⟨e_v34, he_v34⟩
          store_step with Store.builtin_spec_to_z s15 e_v34 (by rw [he_v34]; rfl) h_v33 hinv15 h64 as ⟨v34, s16, hinv16, h_v34⟩ growing hG carrying h_v17 h_v19 h_v32 dropping h_v33 he_v34 e_v34 v33
          store_step with Store.apply_mk_rep s16 v32 v34 _ _ hinv16 h64 h_v32 h_v34 as ⟨v35, s17, hinv17, h_v35⟩ growing hG carrying h_v17 h_v19 dropping h_v32 h_v34 v32 v34
          ite_done hinv17 hG with (eo_ite_false_rep _ hx_23 h_v35)
        · ite_branch hbv_23
          ite_stuck hinv13 hG with hx_23)
      store_step with h_ite_v36 as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_v17 h_v19 dropping h_ite_v36 h_v2 h_v22 hinv13 s13 v2 v22
      step as ⟨e_v37, he_v37⟩
      store_step with Store.builtin_spec_mul s14 e_v37 (by rw [he_v37]; rfl) h_v19 h_v36 hinv14 h64 as ⟨v37, s15, hinv15, h_v37⟩ growing hG carrying h_v17 dropping h_v19 h_v36 he_v37 hinv14 e_v37 s14 v19 v36
      step as ⟨e_v38, he_v38⟩
      store_step with Store.builtin_spec_to_bin s15 e_v38 (by rw [he_v38]; rfl) h_v17 h_v37 hinv15 h64 as ⟨v38, s16, hinv16, h_v38⟩ growing hG carrying dropping h_v17 h_v37 he_v38 hinv15 e_v38 s15 v17 v37
      ite_done hinv16 hG with (eo_ite_false_rep _ hx_12 h_v38)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v39 as ⟨v39, s7, hinv7, h_v39⟩ growing hG carrying dropping h_ite_v39 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v39 in EoCases.__run_evaluate.case_67 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 67 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_67_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_67_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_67 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_67 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_67_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvshl as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvshl) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_67
  · simp only [ite_true]
    exact case_67_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_68_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_68_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_68 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_68 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_68_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_68
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_68
  store_step with CtorSpec.eo_bvlshr.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_68
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_to_z s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_gt s5 e_v11 (by rw [he_v11]; rfl) h_v8 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 dropping h_v10 h_v8 he_v11 hinv5 e_v11 s5 v10 v8
  have h_ite_v39 := (show if_122_eo__24run_5fevaluate s6 v11 v5 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_122_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 v12
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s8 0#u32 (0) (by rfl) hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping
      step as ⟨e_v15, he_v15⟩
      store_step with Store.builtin_spec_to_bin s9 e_v15 (by rw [he_v15]; rfl) h_v13 h_v14 hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_v13 h_v14 he_v15 e_v15 v13 v14
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_12 h_v15)
    · ite_branch hbv_12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_v11 v11
      store_step with ih.eo__24bv_5fbitwidth s7 v16 _ hinv7 h64 (hG.rem hrem) h_v16 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 h_v5 dropping h_v16 v16
      store_step with ih.eo__24run_5fevaluate s8 v5 _ hinv8 h64 (hG.rem hrem) h_v5 as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_v2 h_v17 dropping h_v5 hinv8 s8 v5
      step as ⟨e_v19, he_v19⟩
      store_step with Store.builtin_spec_to_z s9 e_v19 (by rw [he_v19]; rfl) h_v18 hinv9 h64 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying h_v2 h_v17 dropping h_v18 he_v19 hinv9 e_v19 s9 v18
      store_step with ih.eo__24run_5fevaluate s10 v2 _ hinv10 h64 (hG.rem hrem) h_v2 as ⟨v20, s11, hinv11, h_v20⟩ growing hG carrying h_v2 h_v17 h_v19 dropping hinv10 s10
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_to_z s11 e_v21 (by rw [he_v21]; rfl) h_v20 hinv11 h64 as ⟨v21, s12, hinv12, h_v21⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v20 he_v21 hinv11 e_v21 s11 v20
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_is_z s12 e_v22 (by rw [he_v22]; rfl) h_v21 hinv12 h64 as ⟨v22, s13, hinv13, h_v22⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v21 he_v22 hinv12 e_v22 s12 v21
      have h_ite_v36 := (show if_121_eo__24run_5fevaluate s13 v22 v2 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_121_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s13
        rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
        · ite_branch hbv_23
          store_step with ih.eo__24run_5fevaluate s13 v2 _ hinv13 h64 (hG.rem hrem) h_v2 as ⟨v23, s14, hinv14, h_v23⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v22 v22
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_to_z s14 e_v24 (by rw [he_v24]; rfl) h_v23 hinv14 h64 as ⟨v24, s15, hinv15, h_v24⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v23 he_v24 e_v24 v23
          step as ⟨e_v25, he_v25⟩
          store_step with Store.builtin_spec_is_neg s15 e_v25 (by rw [he_v25]; rfl) h_v24 hinv15 h64 as ⟨v25, s16, hinv16, h_v25⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v24 he_v25 e_v25 v24
          have h_ite_v31 := (show if_120_eo__24run_5fevaluate s16 v25 v2 ⦃ r s' => s'.Inv ∧ s16.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_120_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s16
            rcases Store.boolean_value_term h_v25 with ⟨hx_26, hbv_26⟩ | ⟨hx_26, hbv_26⟩ | ⟨hx_26, hbv_26⟩
            · ite_branch hbv_26
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s16 0#u32 (0) (by rfl) hinv16 h64 as ⟨v26, s17, hinv17, h_v26⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v25 v25
              ite_done hinv17 hG with (eo_ite_true_rep _ hx_26 h_v26)
            · ite_branch hbv_26
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s16 2#u32 (2) (by rfl) hinv16 h64 as ⟨v27, s17, hinv17, h_v27⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v25 v25
              store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v28, s18, hinv18, h_v28⟩ growing hG carrying h_v2 h_v17 h_v19 h_v27 dropping
              step as ⟨e_v29, he_v29⟩
              store_step with Store.builtin_spec_to_z s18 e_v29 (by rw [he_v29]; rfl) h_v28 hinv18 h64 as ⟨v29, s19, hinv19, h_v29⟩ growing hG carrying h_v2 h_v17 h_v19 h_v27 dropping h_v28 he_v29 hinv18 e_v29 s18 v28
              step as ⟨e_v30, he_v30⟩
              store_step with Store.builtin_spec_pow s19 e_v30 (by rw [he_v30]; rfl) h_v27 h_v29 hinv19 h64 as ⟨v30, s20, hinv20, h_v30⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v27 h_v29 he_v30 hinv19 e_v30 s19 v27 v29
              ite_done hinv20 hG with (eo_ite_false_rep _ hx_26 h_v30)
            · ite_branch hbv_26
              ite_stuck hinv16 hG with hx_26)
          store_step with h_ite_v31 as ⟨v31, s17, hinv17, h_v31⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_ite_v31 h_v25 v25
          ite_done hinv17 hG with (eo_ite_true_rep _ hx_23 h_v31)
        · ite_branch hbv_23
          store_step with CtorSpec.eo_int_2epow2.constant s13 hinv13 h64 as ⟨v32, s14, hinv14, h_v32⟩ growing hG carrying h_v2 h_v17 h_v19 dropping h_v22 v22
          store_step with ih.eo__24run_5fevaluate s14 v2 _ hinv14 h64 (hG.rem hrem) h_v2 as ⟨v33, s15, hinv15, h_v33⟩ growing hG carrying h_v17 h_v19 h_v32 dropping h_v2 v2
          step as ⟨e_v34, he_v34⟩
          store_step with Store.builtin_spec_to_z s15 e_v34 (by rw [he_v34]; rfl) h_v33 hinv15 h64 as ⟨v34, s16, hinv16, h_v34⟩ growing hG carrying h_v17 h_v19 h_v32 dropping h_v33 he_v34 e_v34 v33
          store_step with Store.apply_mk_rep s16 v32 v34 _ _ hinv16 h64 h_v32 h_v34 as ⟨v35, s17, hinv17, h_v35⟩ growing hG carrying h_v17 h_v19 dropping h_v32 h_v34 v32 v34
          ite_done hinv17 hG with (eo_ite_false_rep _ hx_23 h_v35)
        · ite_branch hbv_23
          ite_stuck hinv13 hG with hx_23)
      store_step with h_ite_v36 as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_v17 h_v19 dropping h_ite_v36 h_v2 h_v22 hinv13 s13 v2 v22
      step as ⟨e_v37, he_v37⟩
      store_step with Store.builtin_spec_int_div s14 e_v37 (by rw [he_v37]; rfl) h_v19 h_v36 hinv14 h64 as ⟨v37, s15, hinv15, h_v37⟩ growing hG carrying h_v17 dropping h_v19 h_v36 he_v37 hinv14 e_v37 s14 v19 v36
      step as ⟨e_v38, he_v38⟩
      store_step with Store.builtin_spec_to_bin s15 e_v38 (by rw [he_v38]; rfl) h_v17 h_v37 hinv15 h64 as ⟨v38, s16, hinv16, h_v38⟩ growing hG carrying dropping h_v17 h_v37 he_v38 hinv15 e_v38 s15 v17 v37
      ite_done hinv16 hG with (eo_ite_false_rep _ hx_12 h_v38)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v39 as ⟨v39, s7, hinv7, h_v39⟩ growing hG carrying dropping h_ite_v39 h_v11 h_v2 h_v5 hinv6 s6 v11 v2 v5
  case_done hinv7 hG with h_v39 in EoCases.__run_evaluate.case_68 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 68 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_68_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_68_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_68 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_68 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_68_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvlshr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvlshr) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_68
  · simp only [ite_true]
    exact case_68_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_69_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_69_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_69 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_69 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_69_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_69
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_69
  store_step with CtorSpec.eo_bvashr.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_69
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 hinv2 s2 v7
  store_step with ih.eo__24run_5fevaluate s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24run_5fevaluate s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping hinv4 s4
  store_step with ih.eo__24eo_5ftypeof s5 v10 _ hinv5 h64 (hG.rem hrem) h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_v10 hinv5 s5 v10
  store_step with ih.eo__24bv_5fbitwidth s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_v11 hinv6 s6 v11
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s7 1#u32 (-1) (by rfl) hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v12 dropping hinv7 s7
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_add s8 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_v12 h_v13 he_v14 hinv8 e_v14 s8 v12 v13
  store_step with ih.eo__24run_5fevaluate s9 v5 _ hinv9 h64 (hG.rem hrem) h_v5 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v14 dropping hinv9 s9
  store_step with ih.eo__24eo_5ftypeof s10 v15 _ hinv10 h64 (hG.rem hrem) h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v14 dropping h_v15 hinv10 s10 v15
  store_step with ih.eo__24bv_5fbitwidth s11 v16 _ hinv11 h64 (hG.rem hrem) h_v16 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v14 dropping h_v16 hinv11 s11 v16
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s12 1#u32 (-1) (by rfl) hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v14 h_v17 dropping hinv12 s12
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_add s13 e_v19 (by rw [he_v19]; rfl) h_v17 h_v18 hinv13 h64 as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 h_v14 dropping h_v17 h_v18 he_v19 hinv13 e_v19 s13 v17 v18
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_extract s14 e_v20 (by rw [he_v20]; rfl) h_v9 h_v14 h_v19 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v14 h_v19 h_v9 he_v20 hinv14 e_v20 s14 v14 v19 v9
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s15 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv15 h64 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v20 dropping hinv15 s15
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_eq s16 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v20 h_v21 he_v22 hinv16 e_v22 s16 v20 v21
  have h_ite_v72 := (show if_126_eo__24run_5fevaluate s17 v22 v5 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_126_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s17
    rcases Store.boolean_value_term h_v22 with ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩ | ⟨hx_23, hbv_23⟩
    · ite_branch hbv_23
      store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v22 v22
      store_step with ih.eo__24eo_5ftypeof s18 v23 _ hinv18 h64 (hG.rem hrem) h_v23 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v23 v23
      store_step with ih.eo__24bv_5fbitwidth s19 v24 _ hinv19 h64 (hG.rem hrem) h_v24 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v24 v24
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s20 1#u32 (-1) (by rfl) hinv20 h64 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v25 dropping
      step as ⟨e_v27, he_v27⟩
      store_step with Store.builtin_spec_add s21 e_v27 (by rw [he_v27]; rfl) h_v25 h_v26 hinv21 h64 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v25 h_v26 he_v27 e_v27 v25 v26
      step as ⟨e_v28, he_v28⟩
      store_step with Store.builtin_spec_is_z s22 e_v28 (by rw [he_v28]; rfl) h_v27 hinv22 h64 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v27 he_v28 e_v28 v27
      have h_ite_v51 := (show if_124_eo__24run_5fevaluate s23 v28 v5 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_124_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s23
        rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
        · ite_branch hbv_29
          store_step with ih.eo__24run_5fevaluate s23 v5 _ hinv23 h64 (hG.rem hrem) h_v5 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v28 v28
          store_step with ih.eo__24eo_5ftypeof s24 v29 _ hinv24 h64 (hG.rem hrem) h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v29 v29
          store_step with ih.eo__24bv_5fbitwidth s25 v30 _ hinv25 h64 (hG.rem hrem) h_v30 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v30 v30
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s26 1#u32 (-1) (by rfl) hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v31 dropping
          step as ⟨e_v33, he_v33⟩
          store_step with Store.builtin_spec_add s27 e_v33 (by rw [he_v33]; rfl) h_v31 h_v32 hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v31 h_v32 he_v33 e_v33 v31 v32
          step as ⟨e_v34, he_v34⟩
          store_step with Store.builtin_spec_is_neg s28 e_v34 (by rw [he_v34]; rfl) h_v33 hinv28 h64 as ⟨v34, s29, hinv29, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v33 he_v34 e_v34 v33
          have h_ite_v43 := (show if_123_eo__24run_5fevaluate s29 v34 v5 ⦃ r s' => s'.Inv ∧ s29.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_123_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s29
            rcases Store.boolean_value_term h_v34 with ⟨hx_35, hbv_35⟩ | ⟨hx_35, hbv_35⟩ | ⟨hx_35, hbv_35⟩
            · ite_branch hbv_35
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s29 0#u32 (0) (by rfl) hinv29 h64 as ⟨v35, s30, hinv30, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v34 v34
              ite_done hinv30 hG with (eo_ite_true_rep _ hx_35 h_v35)
            · ite_branch hbv_35
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s29 2#u32 (2) (by rfl) hinv29 h64 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v34 v34
              store_step with ih.eo__24run_5fevaluate s30 v5 _ hinv30 h64 (hG.rem hrem) h_v5 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v5 h_v8 h_v36 dropping
              store_step with ih.eo__24eo_5ftypeof s31 v37 _ hinv31 h64 (hG.rem hrem) h_v37 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v5 h_v8 h_v36 dropping h_v37 v37
              store_step with ih.eo__24bv_5fbitwidth s32 v38 _ hinv32 h64 (hG.rem hrem) h_v38 as ⟨v39, s33, hinv33, h_v39⟩ growing hG carrying h_v2 h_v5 h_v8 h_v36 dropping h_v38 v38
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s33 1#u32 (-1) (by rfl) hinv33 h64 as ⟨v40, s34, hinv34, h_v40⟩ growing hG carrying h_v2 h_v5 h_v8 h_v36 h_v39 dropping
              step as ⟨e_v41, he_v41⟩
              store_step with Store.builtin_spec_add s34 e_v41 (by rw [he_v41]; rfl) h_v39 h_v40 hinv34 h64 as ⟨v41, s35, hinv35, h_v41⟩ growing hG carrying h_v2 h_v5 h_v8 h_v36 dropping h_v39 h_v40 he_v41 e_v41 v39 v40
              step as ⟨e_v42, he_v42⟩
              store_step with Store.builtin_spec_pow s35 e_v42 (by rw [he_v42]; rfl) h_v36 h_v41 hinv35 h64 as ⟨v42, s36, hinv36, h_v42⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v36 h_v41 he_v42 e_v42 v36 v41
              ite_done hinv36 hG with (eo_ite_false_rep _ hx_35 h_v42)
            · ite_branch hbv_35
              ite_stuck hinv29 hG with hx_35)
          store_step with h_ite_v43 as ⟨v43, s30, hinv30, h_v43⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_ite_v43 h_v34 v34
          ite_done hinv30 hG with (eo_ite_true_rep _ hx_29 h_v43)
        · ite_branch hbv_29
          store_step with CtorSpec.eo_int_2epow2.constant s23 hinv23 h64 as ⟨v44, s24, hinv24, h_v44⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v28 v28
          store_step with ih.eo__24run_5fevaluate s24 v5 _ hinv24 h64 (hG.rem hrem) h_v5 as ⟨v45, s25, hinv25, h_v45⟩ growing hG carrying h_v2 h_v5 h_v8 h_v44 dropping
          store_step with ih.eo__24eo_5ftypeof s25 v45 _ hinv25 h64 (hG.rem hrem) h_v45 as ⟨v46, s26, hinv26, h_v46⟩ growing hG carrying h_v2 h_v5 h_v8 h_v44 dropping h_v45 v45
          store_step with ih.eo__24bv_5fbitwidth s26 v46 _ hinv26 h64 (hG.rem hrem) h_v46 as ⟨v47, s27, hinv27, h_v47⟩ growing hG carrying h_v2 h_v5 h_v8 h_v44 dropping h_v46 v46
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s27 1#u32 (-1) (by rfl) hinv27 h64 as ⟨v48, s28, hinv28, h_v48⟩ growing hG carrying h_v2 h_v5 h_v8 h_v44 h_v47 dropping
          step as ⟨e_v49, he_v49⟩
          store_step with Store.builtin_spec_add s28 e_v49 (by rw [he_v49]; rfl) h_v47 h_v48 hinv28 h64 as ⟨v49, s29, hinv29, h_v49⟩ growing hG carrying h_v2 h_v5 h_v8 h_v44 dropping h_v47 h_v48 he_v49 e_v49 v47 v48
          store_step with Store.apply_mk_rep s29 v44 v49 _ _ hinv29 h64 h_v44 h_v49 as ⟨v50, s30, hinv30, h_v50⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v44 h_v49 v44 v49
          ite_done hinv30 hG with (eo_ite_false_rep _ hx_29 h_v50)
        · ite_branch hbv_29
          ite_stuck hinv23 hG with hx_29)
      store_step with h_ite_v51 as ⟨v51, s24, hinv24, h_v51⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_ite_v51 h_v28 v28
      step as ⟨e_v52, he_v52⟩
      store_step with Store.builtin_spec_neg s24 e_v52 (by rw [he_v52]; rfl) h_v51 hinv24 h64 as ⟨v52, s25, hinv25, h_v52⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v51 he_v52 e_v52 v51
      store_step with ih.eo__24run_5fevaluate s25 v5 _ hinv25 h64 (hG.rem hrem) h_v5 as ⟨v53, s26, hinv26, h_v53⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s26 0#u32 (0) (by rfl) hinv26 h64 as ⟨v54, s27, hinv27, h_v54⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 dropping
      store_step with ih.eo__24run_5fevaluate s27 v5 _ hinv27 h64 (hG.rem hrem) h_v5 as ⟨v55, s28, hinv28, h_v55⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 h_v54 dropping
      store_step with ih.eo__24eo_5ftypeof s28 v55 _ hinv28 h64 (hG.rem hrem) h_v55 as ⟨v56, s29, hinv29, h_v56⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 h_v54 dropping h_v55 v55
      store_step with ih.eo__24bv_5fbitwidth s29 v56 _ hinv29 h64 (hG.rem hrem) h_v56 as ⟨v57, s30, hinv30, h_v57⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 h_v54 dropping h_v56 hinv29 s29 v56
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s30 2#u32 (-2) (by rfl) hinv30 h64 as ⟨v58, s31, hinv31, h_v58⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 h_v54 h_v57 dropping hinv30 s30
      step as ⟨e_v59, he_v59⟩
      store_step with Store.builtin_spec_add s31 e_v59 (by rw [he_v59]; rfl) h_v57 h_v58 hinv31 h64 as ⟨v59, s32, hinv32, h_v59⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 h_v53 h_v54 dropping h_v57 h_v58 he_v59 hinv31 e_v59 s31 v57 v58
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_extract s32 e_v60 (by rw [he_v60]; rfl) h_v53 h_v54 h_v59 hinv32 h64 as ⟨v60, s33, hinv33, h_v60⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 dropping h_v53 h_v54 h_v59 he_v60 hinv32 e_v60 s32 v53 v54 v59
      step as ⟨e_v61, he_v61⟩
      store_step with Store.builtin_spec_to_z s33 e_v61 (by rw [he_v61]; rfl) h_v60 hinv33 h64 as ⟨v61, s34, hinv34, h_v61⟩ growing hG carrying h_v2 h_v5 h_v8 h_v52 dropping h_v60 he_v61 hinv33 e_v61 s33 v60
      step as ⟨e_v62, he_v62⟩
      store_step with Store.builtin_spec_add s34 e_v62 (by rw [he_v62]; rfl) h_v52 h_v61 hinv34 h64 as ⟨v62, s35, hinv35, h_v62⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v52 h_v61 he_v62 hinv34 e_v62 s34 v52 v61
      ite_done hinv35 hG with (eo_ite_true_rep _ hx_23 h_v62)
    · ite_branch hbv_23
      store_step with ih.eo__24run_5fevaluate s17 v5 _ hinv17 h64 (hG.rem hrem) h_v5 as ⟨v63, s18, hinv18, h_v63⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v22 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s18 0#u32 (0) (by rfl) hinv18 h64 as ⟨v64, s19, hinv19, h_v64⟩ growing hG carrying h_v2 h_v5 h_v8 h_v63 dropping
      store_step with ih.eo__24run_5fevaluate s19 v5 _ hinv19 h64 (hG.rem hrem) h_v5 as ⟨v65, s20, hinv20, h_v65⟩ growing hG carrying h_v2 h_v8 h_v63 h_v64 dropping h_v5 v5
      store_step with ih.eo__24eo_5ftypeof s20 v65 _ hinv20 h64 (hG.rem hrem) h_v65 as ⟨v66, s21, hinv21, h_v66⟩ growing hG carrying h_v2 h_v8 h_v63 h_v64 dropping h_v65 v65
      store_step with ih.eo__24bv_5fbitwidth s21 v66 _ hinv21 h64 (hG.rem hrem) h_v66 as ⟨v67, s22, hinv22, h_v67⟩ growing hG carrying h_v2 h_v8 h_v63 h_v64 dropping h_v66 v66
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s22 2#u32 (-2) (by rfl) hinv22 h64 as ⟨v68, s23, hinv23, h_v68⟩ growing hG carrying h_v2 h_v8 h_v63 h_v64 h_v67 dropping
      step as ⟨e_v69, he_v69⟩
      store_step with Store.builtin_spec_add s23 e_v69 (by rw [he_v69]; rfl) h_v67 h_v68 hinv23 h64 as ⟨v69, s24, hinv24, h_v69⟩ growing hG carrying h_v2 h_v8 h_v63 h_v64 dropping h_v67 h_v68 he_v69 e_v69 v67 v68
      step as ⟨e_v70, he_v70⟩
      store_step with Store.builtin_spec_extract s24 e_v70 (by rw [he_v70]; rfl) h_v63 h_v64 h_v69 hinv24 h64 as ⟨v70, s25, hinv25, h_v70⟩ growing hG carrying h_v2 h_v8 dropping h_v63 h_v64 h_v69 he_v70 e_v70 v63 v64 v69
      step as ⟨e_v71, he_v71⟩
      store_step with Store.builtin_spec_to_z s25 e_v71 (by rw [he_v71]; rfl) h_v70 hinv25 h64 as ⟨v71, s26, hinv26, h_v71⟩ growing hG carrying h_v2 h_v8 dropping h_v70 he_v71 e_v71 v70
      ite_done hinv26 hG with (eo_ite_false_rep _ hx_23 h_v71)
    · ite_branch hbv_23
      ite_stuck hinv17 hG with hx_23)
  store_step with h_ite_v72 as ⟨v72, s18, hinv18, h_v72⟩ growing hG carrying h_v2 h_v8 dropping h_ite_v72 h_v22 h_v5 hinv17 s17 v22 v5
  store_step with ih.eo__24run_5fevaluate s18 v2 _ hinv18 h64 (hG.rem hrem) h_v2 as ⟨v73, s19, hinv19, h_v73⟩ growing hG carrying h_v2 h_v8 h_v72 dropping hinv18 s18
  step as ⟨e_v74, he_v74⟩
  store_step with Store.builtin_spec_to_z s19 e_v74 (by rw [he_v74]; rfl) h_v73 hinv19 h64 as ⟨v74, s20, hinv20, h_v74⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v73 he_v74 hinv19 e_v74 s19 v73
  step as ⟨e_v75, he_v75⟩
  store_step with Store.builtin_spec_is_z s20 e_v75 (by rw [he_v75]; rfl) h_v74 hinv20 h64 as ⟨v75, s21, hinv21, h_v75⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v74 he_v75 hinv20 e_v75 s20 v74
  have h_ite_v89 := (show if_128_eo__24run_5fevaluate s21 v75 v2 ⦃ r s' => s'.Inv ∧ s21.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_128_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s21
    rcases Store.boolean_value_term h_v75 with ⟨hx_76, hbv_76⟩ | ⟨hx_76, hbv_76⟩ | ⟨hx_76, hbv_76⟩
    · ite_branch hbv_76
      store_step with ih.eo__24run_5fevaluate s21 v2 _ hinv21 h64 (hG.rem hrem) h_v2 as ⟨v76, s22, hinv22, h_v76⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v75 v75
      step as ⟨e_v77, he_v77⟩
      store_step with Store.builtin_spec_to_z s22 e_v77 (by rw [he_v77]; rfl) h_v76 hinv22 h64 as ⟨v77, s23, hinv23, h_v77⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v76 he_v77 e_v77 v76
      step as ⟨e_v78, he_v78⟩
      store_step with Store.builtin_spec_is_neg s23 e_v78 (by rw [he_v78]; rfl) h_v77 hinv23 h64 as ⟨v78, s24, hinv24, h_v78⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v77 he_v78 e_v78 v77
      have h_ite_v84 := (show if_127_eo__24run_5fevaluate s24 v78 v2 ⦃ r s' => s'.Inv ∧ s24.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_127_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s24
        rcases Store.boolean_value_term h_v78 with ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩ | ⟨hx_79, hbv_79⟩
        · ite_branch hbv_79
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s24 0#u32 (0) (by rfl) hinv24 h64 as ⟨v79, s25, hinv25, h_v79⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v78 v78
          ite_done hinv25 hG with (eo_ite_true_rep _ hx_79 h_v79)
        · ite_branch hbv_79
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s24 2#u32 (2) (by rfl) hinv24 h64 as ⟨v80, s25, hinv25, h_v80⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v78 v78
          store_step with ih.eo__24run_5fevaluate s25 v2 _ hinv25 h64 (hG.rem hrem) h_v2 as ⟨v81, s26, hinv26, h_v81⟩ growing hG carrying h_v2 h_v8 h_v72 h_v80 dropping
          step as ⟨e_v82, he_v82⟩
          store_step with Store.builtin_spec_to_z s26 e_v82 (by rw [he_v82]; rfl) h_v81 hinv26 h64 as ⟨v82, s27, hinv27, h_v82⟩ growing hG carrying h_v2 h_v8 h_v72 h_v80 dropping h_v81 he_v82 hinv26 e_v82 s26 v81
          step as ⟨e_v83, he_v83⟩
          store_step with Store.builtin_spec_pow s27 e_v83 (by rw [he_v83]; rfl) h_v80 h_v82 hinv27 h64 as ⟨v83, s28, hinv28, h_v83⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v80 h_v82 he_v83 hinv27 e_v83 s27 v80 v82
          ite_done hinv28 hG with (eo_ite_false_rep _ hx_79 h_v83)
        · ite_branch hbv_79
          ite_stuck hinv24 hG with hx_79)
      store_step with h_ite_v84 as ⟨v84, s25, hinv25, h_v84⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_ite_v84 h_v78 v78
      ite_done hinv25 hG with (eo_ite_true_rep _ hx_76 h_v84)
    · ite_branch hbv_76
      store_step with CtorSpec.eo_int_2epow2.constant s21 hinv21 h64 as ⟨v85, s22, hinv22, h_v85⟩ growing hG carrying h_v2 h_v8 h_v72 dropping h_v75 v75
      store_step with ih.eo__24run_5fevaluate s22 v2 _ hinv22 h64 (hG.rem hrem) h_v2 as ⟨v86, s23, hinv23, h_v86⟩ growing hG carrying h_v8 h_v72 h_v85 dropping h_v2 v2
      step as ⟨e_v87, he_v87⟩
      store_step with Store.builtin_spec_to_z s23 e_v87 (by rw [he_v87]; rfl) h_v86 hinv23 h64 as ⟨v87, s24, hinv24, h_v87⟩ growing hG carrying h_v8 h_v72 h_v85 dropping h_v86 he_v87 e_v87 v86
      store_step with Store.apply_mk_rep s24 v85 v87 _ _ hinv24 h64 h_v85 h_v87 as ⟨v88, s25, hinv25, h_v88⟩ growing hG carrying h_v8 h_v72 dropping h_v85 h_v87 v85 v87
      ite_done hinv25 hG with (eo_ite_false_rep _ hx_76 h_v88)
    · ite_branch hbv_76
      ite_stuck hinv21 hG with hx_76)
  store_step with h_ite_v89 as ⟨v89, s22, hinv22, h_v89⟩ growing hG carrying h_v8 h_v72 dropping h_ite_v89 h_v2 h_v75 hinv21 s21 v2 v75
  step as ⟨e_v90, he_v90⟩
  store_step with Store.builtin_spec_int_div s22 e_v90 (by rw [he_v90]; rfl) h_v72 h_v89 hinv22 h64 as ⟨v90, s23, hinv23, h_v90⟩ growing hG carrying h_v8 dropping h_v72 h_v89 he_v90 hinv22 e_v90 s22 v72 v89
  step as ⟨e_v91, he_v91⟩
  store_step with Store.builtin_spec_to_bin s23 e_v91 (by rw [he_v91]; rfl) h_v8 h_v90 hinv23 h64 as ⟨v91, s24, hinv24, h_v91⟩ growing hG carrying dropping h_v8 h_v90 he_v91 hinv23 e_v91 s23 v8 v90
  case_done hinv24 hG with h_v91 in EoCases.__run_evaluate.case_69 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option maxHeartbeats 18000000 in
/-- Case 69 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_69_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_69_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_69 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_69 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_69_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvashr as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvashr) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_69
  · simp only [ite_true]
    exact case_69_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_70_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_70_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_70 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_70 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_70_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_70
  pat_destruct CtorSpec.eo_repeat.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__run_evaluate.case_70
  obtain hn_v4 := CtorSpec.eo_repeat.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24run_5fevaluate s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_is_z s1 e_v6 (by rw [he_v6]; rfl) h_v5 hinv1 h64 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_v5 he_v6 hinv1 e_v6 s1 v5
  store_step with ih.eo__24run_5fevaluate s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying h_v2 h_v4 h_v6 dropping hinv2 s2
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_is_neg s3 e_v8 (by rw [he_v8]; rfl) h_v7 hinv3 h64 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying h_v2 h_v4 h_v6 dropping h_v7 he_v8 hinv3 e_v8 s3 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_not s4 e_v9 (by rw [he_v9]; rfl) h_v8 hinv4 h64 as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying h_v2 h_v4 h_v6 dropping h_v8 he_v9 hinv4 e_v9 s4 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_and s5 e_v10 (by rw [he_v10]; rfl) h_v6 h_v9 hinv5 h64 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying h_v2 h_v4 dropping h_v6 h_v9 he_v10 hinv5 e_v10 s5 v6 v9
  have h_ite_v20 := (show if_131_eo__24run_5fevaluate s6 v10 v2 v4 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_131_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
    · ite_branch hbv_11
      store_step with CtorSpec.eo_concat.constant s6 hinv6 h64 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying h_v2 h_v4 dropping h_v10 v10
      store_step with ih.eo__24run_5fevaluate s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying h_v2 h_v4 h_v11 dropping
      store_step with ih.eo__24run_5fevaluate s8 v4 _ hinv8 h64 (hG.rem hrem) h_v4 as ⟨v13, s9, hinv9, h_v13⟩ growing hG carrying h_v2 h_v4 h_v11 h_v12 dropping
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_list_repeat n ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s9 e_v14 (by rw [he_v14]; rfl) h_v11 h_v12 h_v13 hinv9 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v14, s10, hinv10, h_v14⟩ growing hG carrying h_v2 h_v4 dropping h_v11 h_v12 h_v13 he_v14 e_v14 v11 v12 v13
      store_step with ih.eo__24bv_5feval_5fconcat s10 v14 _ hinv10 h64 (hG.rem hrem) h_v14 as ⟨v15, s11, hinv11, h_v15⟩ growing hG carrying h_v2 h_v4 dropping h_v14 v14
      ite_done hinv11 hG with (eo_ite_true_rep _ hx_11 h_v15)
    · ite_branch hbv_11
      store_step with ih.eo__24run_5fevaluate s6 v4 _ hinv6 h64 (hG.rem hrem) h_v4 as ⟨v16, s7, hinv7, h_v16⟩ growing hG carrying h_v2 dropping h_v10 h_v4 v10 v4
      step as ⟨e_v17, he_v17⟩
      store_step with CtorSpec.eo_repeat.construct s7 e_v17 (by rw [he_v17]; rfl) h_v16 hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying h_v2 dropping h_v16 he_v17 e_v17 v16
      store_step with ih.eo__24run_5fevaluate s8 v2 _ hinv8 h64 (hG.rem hrem) h_v2 as ⟨v18, s9, hinv9, h_v18⟩ growing hG carrying h_v17 dropping h_v2 hinv8 s8 v2
      store_step with Store.apply_mk_rep s9 v17 v18 _ _ hinv9 h64 h_v17 h_v18 as ⟨v19, s10, hinv10, h_v19⟩ growing hG carrying dropping h_v17 h_v18 hinv9 s9 v17 v18
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_11 h_v19)
    · ite_branch hbv_11
      ite_stuck hinv6 hG with hx_11)
  store_step with h_ite_v20 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying dropping h_ite_v20 h_v10 h_v2 h_v4 hinv6 s6 v10 v2 v4
  case_done hinv7 hG with h_v20 in EoCases.__run_evaluate.case_70 using hn_a0 hn_v1 hn_v2 hn_v4

set_option maxHeartbeats 18000000 in
theorem case_71_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_71_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_71 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_71_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_71
  pat_destruct CtorSpec.eo_sign_5fextend.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__run_evaluate.case_71
  obtain hn_v4 := CtorSpec.eo_sign_5fextend.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24run_5fevaluate s v2 _ hinv h64 hrem h_v2 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_v5 hinv1 s1 v5
  store_step with ih.eo__24bv_5fbitwidth s2 v6 _ hinv2 h64 (hG.rem hrem) h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying h_v2 h_v4 dropping h_v6 hinv2 s2 v6
  store_step with ih.eo__24run_5fevaluate s3 v4 _ hinv3 h64 (hG.rem hrem) h_v4 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v4 hinv3 s3 v4
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s4 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv4 h64 as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 he_v9 hinv4 e_v9 s4 v7 v8
  store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying h_v2 h_v9 dropping hinv5 s5
  store_step with ih.eo__24run_5fevaluate s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying h_v2 h_v9 h_v10 dropping hinv6 s6
  store_step with ih.eo__24eo_5ftypeof s7 v11 _ hinv7 h64 (hG.rem hrem) h_v11 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v11 hinv7 s7 v11
  store_step with ih.eo__24bv_5fbitwidth s8 v12 _ hinv8 h64 (hG.rem hrem) h_v12 as ⟨v13, s9, hinv9, h_v13⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v12 hinv8 s8 v12
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s9 1#u32 (-1) (by rfl) hinv9 h64 as ⟨v14, s10, hinv10, h_v14⟩ growing hG carrying h_v2 h_v9 h_v10 h_v13 dropping hinv9 s9
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_add s10 e_v15 (by rw [he_v15]; rfl) h_v13 h_v14 hinv10 h64 as ⟨v15, s11, hinv11, h_v15⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_v13 h_v14 he_v15 hinv10 e_v15 s10 v13 v14
  store_step with ih.eo__24run_5fevaluate s11 v2 _ hinv11 h64 (hG.rem hrem) h_v2 as ⟨v16, s12, hinv12, h_v16⟩ growing hG carrying h_v2 h_v9 h_v10 h_v15 dropping hinv11 s11
  store_step with ih.eo__24eo_5ftypeof s12 v16 _ hinv12 h64 (hG.rem hrem) h_v16 as ⟨v17, s13, hinv13, h_v17⟩ growing hG carrying h_v2 h_v9 h_v10 h_v15 dropping h_v16 hinv12 s12 v16
  store_step with ih.eo__24bv_5fbitwidth s13 v17 _ hinv13 h64 (hG.rem hrem) h_v17 as ⟨v18, s14, hinv14, h_v18⟩ growing hG carrying h_v2 h_v9 h_v10 h_v15 dropping h_v17 hinv13 s13 v17
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s14 1#u32 (-1) (by rfl) hinv14 h64 as ⟨v19, s15, hinv15, h_v19⟩ growing hG carrying h_v2 h_v9 h_v10 h_v15 h_v18 dropping hinv14 s14
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_add s15 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv15 h64 as ⟨v20, s16, hinv16, h_v20⟩ growing hG carrying h_v2 h_v9 h_v10 h_v15 dropping h_v18 h_v19 he_v20 hinv15 e_v20 s15 v18 v19
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_extract s16 e_v21 (by rw [he_v21]; rfl) h_v10 h_v15 h_v20 hinv16 h64 as ⟨v21, s17, hinv17, h_v21⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v15 h_v20 he_v21 hinv16 e_v21 s16 v10 v15 v20
  try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
  store_step with Store.literal_binary_u32_spec s17 1#u32 1#u32 (1) (1) rfl rfl (by unfold Tree.okBv; norm_num) hinv17 h64 as ⟨v22, s18, hinv18, h_v22⟩ growing hG carrying h_v2 h_v9 h_v21 dropping hinv17 s17
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_eq s18 e_v23 (by rw [he_v23]; rfl) h_v21 h_v22 hinv18 h64 as ⟨v23, s19, hinv19, h_v23⟩ growing hG carrying h_v2 h_v9 dropping h_v21 h_v22 he_v23 hinv18 e_v23 s18 v21 v22
  have h_ite_v73 := (show if_135_eo__24run_5fevaluate s19 v23 v2 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_135_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s19
    rcases Store.boolean_value_term h_v23 with ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩ | ⟨hx_24, hbv_24⟩
    · ite_branch hbv_24
      store_step with ih.eo__24run_5fevaluate s19 v2 _ hinv19 h64 (hG.rem hrem) h_v2 as ⟨v24, s20, hinv20, h_v24⟩ growing hG carrying h_v2 h_v9 dropping h_v23 v23
      store_step with ih.eo__24eo_5ftypeof s20 v24 _ hinv20 h64 (hG.rem hrem) h_v24 as ⟨v25, s21, hinv21, h_v25⟩ growing hG carrying h_v2 h_v9 dropping h_v24 v24
      store_step with ih.eo__24bv_5fbitwidth s21 v25 _ hinv21 h64 (hG.rem hrem) h_v25 as ⟨v26, s22, hinv22, h_v26⟩ growing hG carrying h_v2 h_v9 dropping h_v25 v25
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s22 1#u32 (-1) (by rfl) hinv22 h64 as ⟨v27, s23, hinv23, h_v27⟩ growing hG carrying h_v2 h_v9 h_v26 dropping
      step as ⟨e_v28, he_v28⟩
      store_step with Store.builtin_spec_add s23 e_v28 (by rw [he_v28]; rfl) h_v26 h_v27 hinv23 h64 as ⟨v28, s24, hinv24, h_v28⟩ growing hG carrying h_v2 h_v9 dropping h_v26 h_v27 he_v28 e_v28 v26 v27
      step as ⟨e_v29, he_v29⟩
      store_step with Store.builtin_spec_is_z s24 e_v29 (by rw [he_v29]; rfl) h_v28 hinv24 h64 as ⟨v29, s25, hinv25, h_v29⟩ growing hG carrying h_v2 h_v9 dropping h_v28 he_v29 e_v29 v28
      have h_ite_v52 := (show if_133_eo__24run_5fevaluate s25 v29 v2 ⦃ r s' => s'.Inv ∧ s25.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_133_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s25
        rcases Store.boolean_value_term h_v29 with ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩ | ⟨hx_30, hbv_30⟩
        · ite_branch hbv_30
          store_step with ih.eo__24run_5fevaluate s25 v2 _ hinv25 h64 (hG.rem hrem) h_v2 as ⟨v30, s26, hinv26, h_v30⟩ growing hG carrying h_v2 h_v9 dropping h_v29 v29
          store_step with ih.eo__24eo_5ftypeof s26 v30 _ hinv26 h64 (hG.rem hrem) h_v30 as ⟨v31, s27, hinv27, h_v31⟩ growing hG carrying h_v2 h_v9 dropping h_v30 v30
          store_step with ih.eo__24bv_5fbitwidth s27 v31 _ hinv27 h64 (hG.rem hrem) h_v31 as ⟨v32, s28, hinv28, h_v32⟩ growing hG carrying h_v2 h_v9 dropping h_v31 v31
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s28 1#u32 (-1) (by rfl) hinv28 h64 as ⟨v33, s29, hinv29, h_v33⟩ growing hG carrying h_v2 h_v9 h_v32 dropping
          step as ⟨e_v34, he_v34⟩
          store_step with Store.builtin_spec_add s29 e_v34 (by rw [he_v34]; rfl) h_v32 h_v33 hinv29 h64 as ⟨v34, s30, hinv30, h_v34⟩ growing hG carrying h_v2 h_v9 dropping h_v32 h_v33 he_v34 e_v34 v32 v33
          step as ⟨e_v35, he_v35⟩
          store_step with Store.builtin_spec_is_neg s30 e_v35 (by rw [he_v35]; rfl) h_v34 hinv30 h64 as ⟨v35, s31, hinv31, h_v35⟩ growing hG carrying h_v2 h_v9 dropping h_v34 he_v35 e_v35 v34
          have h_ite_v44 := (show if_132_eo__24run_5fevaluate s31 v35 v2 ⦃ r s' => s'.Inv ∧ s31.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_132_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s31
            rcases Store.boolean_value_term h_v35 with ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩ | ⟨hx_36, hbv_36⟩
            · ite_branch hbv_36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s31 0#u32 (0) (by rfl) hinv31 h64 as ⟨v36, s32, hinv32, h_v36⟩ growing hG carrying h_v2 h_v9 dropping h_v35 v35
              ite_done hinv32 hG with (eo_ite_true_rep _ hx_36 h_v36)
            · ite_branch hbv_36
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_u32_spec s31 2#u32 (2) (by rfl) hinv31 h64 as ⟨v37, s32, hinv32, h_v37⟩ growing hG carrying h_v2 h_v9 dropping h_v35 v35
              store_step with ih.eo__24run_5fevaluate s32 v2 _ hinv32 h64 (hG.rem hrem) h_v2 as ⟨v38, s33, hinv33, h_v38⟩ growing hG carrying h_v2 h_v9 h_v37 dropping
              store_step with ih.eo__24eo_5ftypeof s33 v38 _ hinv33 h64 (hG.rem hrem) h_v38 as ⟨v39, s34, hinv34, h_v39⟩ growing hG carrying h_v2 h_v9 h_v37 dropping h_v38 v38
              store_step with ih.eo__24bv_5fbitwidth s34 v39 _ hinv34 h64 (hG.rem hrem) h_v39 as ⟨v40, s35, hinv35, h_v40⟩ growing hG carrying h_v2 h_v9 h_v37 dropping h_v39 v39
              try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
              store_step with Store.literal_int_neg_u32_spec s35 1#u32 (-1) (by rfl) hinv35 h64 as ⟨v41, s36, hinv36, h_v41⟩ growing hG carrying h_v2 h_v9 h_v37 h_v40 dropping
              step as ⟨e_v42, he_v42⟩
              store_step with Store.builtin_spec_add s36 e_v42 (by rw [he_v42]; rfl) h_v40 h_v41 hinv36 h64 as ⟨v42, s37, hinv37, h_v42⟩ growing hG carrying h_v2 h_v9 h_v37 dropping h_v40 h_v41 he_v42 e_v42 v40 v41
              step as ⟨e_v43, he_v43⟩
              store_step with Store.builtin_spec_pow s37 e_v43 (by rw [he_v43]; rfl) h_v37 h_v42 hinv37 h64 as ⟨v43, s38, hinv38, h_v43⟩ growing hG carrying h_v2 h_v9 dropping h_v37 h_v42 he_v43 e_v43 v37 v42
              ite_done hinv38 hG with (eo_ite_false_rep _ hx_36 h_v43)
            · ite_branch hbv_36
              ite_stuck hinv31 hG with hx_36)
          store_step with h_ite_v44 as ⟨v44, s32, hinv32, h_v44⟩ growing hG carrying h_v2 h_v9 dropping h_ite_v44 h_v35 v35
          ite_done hinv32 hG with (eo_ite_true_rep _ hx_30 h_v44)
        · ite_branch hbv_30
          store_step with CtorSpec.eo_int_2epow2.constant s25 hinv25 h64 as ⟨v45, s26, hinv26, h_v45⟩ growing hG carrying h_v2 h_v9 dropping h_v29 v29
          store_step with ih.eo__24run_5fevaluate s26 v2 _ hinv26 h64 (hG.rem hrem) h_v2 as ⟨v46, s27, hinv27, h_v46⟩ growing hG carrying h_v2 h_v9 h_v45 dropping
          store_step with ih.eo__24eo_5ftypeof s27 v46 _ hinv27 h64 (hG.rem hrem) h_v46 as ⟨v47, s28, hinv28, h_v47⟩ growing hG carrying h_v2 h_v9 h_v45 dropping h_v46 v46
          store_step with ih.eo__24bv_5fbitwidth s28 v47 _ hinv28 h64 (hG.rem hrem) h_v47 as ⟨v48, s29, hinv29, h_v48⟩ growing hG carrying h_v2 h_v9 h_v45 dropping h_v47 v47
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_neg_u32_spec s29 1#u32 (-1) (by rfl) hinv29 h64 as ⟨v49, s30, hinv30, h_v49⟩ growing hG carrying h_v2 h_v9 h_v45 h_v48 dropping
          step as ⟨e_v50, he_v50⟩
          store_step with Store.builtin_spec_add s30 e_v50 (by rw [he_v50]; rfl) h_v48 h_v49 hinv30 h64 as ⟨v50, s31, hinv31, h_v50⟩ growing hG carrying h_v2 h_v9 h_v45 dropping h_v48 h_v49 he_v50 e_v50 v48 v49
          store_step with Store.apply_mk_rep s31 v45 v50 _ _ hinv31 h64 h_v45 h_v50 as ⟨v51, s32, hinv32, h_v51⟩ growing hG carrying h_v2 h_v9 dropping h_v45 h_v50 v45 v50
          ite_done hinv32 hG with (eo_ite_false_rep _ hx_30 h_v51)
        · ite_branch hbv_30
          ite_stuck hinv25 hG with hx_30)
      store_step with h_ite_v52 as ⟨v52, s26, hinv26, h_v52⟩ growing hG carrying h_v2 h_v9 dropping h_ite_v52 h_v29 v29
      step as ⟨e_v53, he_v53⟩
      store_step with Store.builtin_spec_neg s26 e_v53 (by rw [he_v53]; rfl) h_v52 hinv26 h64 as ⟨v53, s27, hinv27, h_v53⟩ growing hG carrying h_v2 h_v9 dropping h_v52 he_v53 e_v53 v52
      store_step with ih.eo__24run_5fevaluate s27 v2 _ hinv27 h64 (hG.rem hrem) h_v2 as ⟨v54, s28, hinv28, h_v54⟩ growing hG carrying h_v2 h_v9 h_v53 dropping
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s28 0#u32 (0) (by rfl) hinv28 h64 as ⟨v55, s29, hinv29, h_v55⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 dropping
      store_step with ih.eo__24run_5fevaluate s29 v2 _ hinv29 h64 (hG.rem hrem) h_v2 as ⟨v56, s30, hinv30, h_v56⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 h_v55 dropping hinv29 s29
      store_step with ih.eo__24eo_5ftypeof s30 v56 _ hinv30 h64 (hG.rem hrem) h_v56 as ⟨v57, s31, hinv31, h_v57⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 h_v55 dropping h_v56 hinv30 s30 v56
      store_step with ih.eo__24bv_5fbitwidth s31 v57 _ hinv31 h64 (hG.rem hrem) h_v57 as ⟨v58, s32, hinv32, h_v58⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 h_v55 dropping h_v57 hinv31 s31 v57
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s32 2#u32 (-2) (by rfl) hinv32 h64 as ⟨v59, s33, hinv33, h_v59⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 h_v55 h_v58 dropping hinv32 s32
      step as ⟨e_v60, he_v60⟩
      store_step with Store.builtin_spec_add s33 e_v60 (by rw [he_v60]; rfl) h_v58 h_v59 hinv33 h64 as ⟨v60, s34, hinv34, h_v60⟩ growing hG carrying h_v2 h_v9 h_v53 h_v54 h_v55 dropping h_v58 h_v59 he_v60 hinv33 e_v60 s33 v58 v59
      step as ⟨e_v61, he_v61⟩
      store_step with Store.builtin_spec_extract s34 e_v61 (by rw [he_v61]; rfl) h_v54 h_v55 h_v60 hinv34 h64 as ⟨v61, s35, hinv35, h_v61⟩ growing hG carrying h_v2 h_v9 h_v53 dropping h_v54 h_v55 h_v60 he_v61 hinv34 e_v61 s34 v54 v55 v60
      step as ⟨e_v62, he_v62⟩
      store_step with Store.builtin_spec_to_z s35 e_v62 (by rw [he_v62]; rfl) h_v61 hinv35 h64 as ⟨v62, s36, hinv36, h_v62⟩ growing hG carrying h_v2 h_v9 h_v53 dropping h_v61 he_v62 hinv35 e_v62 s35 v61
      step as ⟨e_v63, he_v63⟩
      store_step with Store.builtin_spec_add s36 e_v63 (by rw [he_v63]; rfl) h_v53 h_v62 hinv36 h64 as ⟨v63, s37, hinv37, h_v63⟩ growing hG carrying h_v2 h_v9 dropping h_v53 h_v62 he_v63 hinv36 e_v63 s36 v53 v62
      ite_done hinv37 hG with (eo_ite_true_rep _ hx_24 h_v63)
    · ite_branch hbv_24
      store_step with ih.eo__24run_5fevaluate s19 v2 _ hinv19 h64 (hG.rem hrem) h_v2 as ⟨v64, s20, hinv20, h_v64⟩ growing hG carrying h_v2 h_v9 dropping h_v23 v23
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s20 0#u32 (0) (by rfl) hinv20 h64 as ⟨v65, s21, hinv21, h_v65⟩ growing hG carrying h_v2 h_v9 h_v64 dropping
      store_step with ih.eo__24run_5fevaluate s21 v2 _ hinv21 h64 (hG.rem hrem) h_v2 as ⟨v66, s22, hinv22, h_v66⟩ growing hG carrying h_v9 h_v64 h_v65 dropping h_v2 v2
      store_step with ih.eo__24eo_5ftypeof s22 v66 _ hinv22 h64 (hG.rem hrem) h_v66 as ⟨v67, s23, hinv23, h_v67⟩ growing hG carrying h_v9 h_v64 h_v65 dropping h_v66 hinv22 s22 v66
      store_step with ih.eo__24bv_5fbitwidth s23 v67 _ hinv23 h64 (hG.rem hrem) h_v67 as ⟨v68, s24, hinv24, h_v68⟩ growing hG carrying h_v9 h_v64 h_v65 dropping h_v67 hinv23 s23 v67
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s24 2#u32 (-2) (by rfl) hinv24 h64 as ⟨v69, s25, hinv25, h_v69⟩ growing hG carrying h_v9 h_v64 h_v65 h_v68 dropping hinv24 s24
      step as ⟨e_v70, he_v70⟩
      store_step with Store.builtin_spec_add s25 e_v70 (by rw [he_v70]; rfl) h_v68 h_v69 hinv25 h64 as ⟨v70, s26, hinv26, h_v70⟩ growing hG carrying h_v9 h_v64 h_v65 dropping h_v68 h_v69 he_v70 hinv25 e_v70 s25 v68 v69
      step as ⟨e_v71, he_v71⟩
      store_step with Store.builtin_spec_extract s26 e_v71 (by rw [he_v71]; rfl) h_v64 h_v65 h_v70 hinv26 h64 as ⟨v71, s27, hinv27, h_v71⟩ growing hG carrying h_v9 dropping h_v64 h_v65 h_v70 he_v71 hinv26 e_v71 s26 v64 v65 v70
      step as ⟨e_v72, he_v72⟩
      store_step with Store.builtin_spec_to_z s27 e_v72 (by rw [he_v72]; rfl) h_v71 hinv27 h64 as ⟨v72, s28, hinv28, h_v72⟩ growing hG carrying h_v9 dropping h_v71 he_v72 hinv27 e_v72 s27 v71
      ite_done hinv28 hG with (eo_ite_false_rep _ hx_24 h_v72)
    · ite_branch hbv_24
      ite_stuck hinv19 hG with hx_24)
  store_step with h_ite_v73 as ⟨v73, s20, hinv20, h_v73⟩ growing hG carrying h_v9 dropping h_ite_v73 h_v2 h_v23 hinv19 s19 v2 v23
  step as ⟨e_v74, he_v74⟩
  store_step with Store.builtin_spec_to_bin s20 e_v74 (by rw [he_v74]; rfl) h_v9 h_v73 hinv20 h64 as ⟨v74, s21, hinv21, h_v74⟩ growing hG carrying dropping h_v73 h_v9 he_v74 hinv20 e_v74 s20 v73 v9
  case_done hinv21 hG with h_v74 in EoCases.__run_evaluate.case_71 using hn_a0 hn_v1 hn_v2 hn_v4

set_option maxHeartbeats 18000000 in
theorem case_72_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_72_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_72 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_72 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_72_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_72
  pat_destruct CtorSpec.eo_zero_5fextend.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__run_evaluate.case_72
  obtain hn_v4 := CtorSpec.eo_zero_5fextend.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24run_5fevaluate s v2 _ hinv h64 hrem h_v2 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_v5 hinv1 s1 v5
  store_step with ih.eo__24bv_5fbitwidth s2 v6 _ hinv2 h64 (hG.rem hrem) h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying h_v2 h_v4 dropping h_v6 hinv2 s2 v6
  store_step with ih.eo__24run_5fevaluate s3 v4 _ hinv3 h64 (hG.rem hrem) h_v4 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v4 hinv3 s3 v4
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_add s4 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv4 h64 as ⟨v9, s5, hinv5, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 he_v9 hinv4 e_v9 s4 v7 v8
  store_step with ih.eo__24run_5fevaluate s5 v2 _ hinv5 h64 (hG.rem hrem) h_v2 as ⟨v10, s6, hinv6, h_v10⟩ growing hG carrying h_v9 dropping h_v2 hinv5 s5 v2
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_to_z s6 e_v11 (by rw [he_v11]; rfl) h_v10 hinv6 h64 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying h_v9 dropping h_v10 he_v11 hinv6 e_v11 s6 v10
  step as ⟨e_v12, he_v12⟩
  store_step with Store.builtin_spec_to_bin s7 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv7 h64 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying dropping h_v11 h_v9 he_v12 hinv7 e_v12 s7 v11 v9
  case_done hinv8 hG with h_v12 in EoCases.__run_evaluate.case_72 using hn_a0 hn_v1 hn_v2 hn_v4

set_option maxHeartbeats 18000000 in
theorem case_73_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_73_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_73 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_73 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_73_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_73
  store_step with CtorSpec.eo__40bvsize.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_73
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24bv_5fbitwidth s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_73 using hn_a0 hn_v1 hn_v2

set_option linter.internalConstructors false in
set_option maxHeartbeats 18000000 in
/-- Case 73 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_73_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_73_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_73 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_73 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_73_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40bvsize as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_bvsize) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_73
  · simp only [ite_true]
    exact case_73_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_74_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_74_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_74 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_74 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_74_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_74
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__run_evaluate.case_74
  obtain hn_v4 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24run_5fevaluate s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_to_bin s2 e_v7 (by rw [he_v7]; rfl) h_v5 h_v6 hinv2 h64 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv2 e_v7 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__run_evaluate.case_74 using hn_a0 hn_v1 hn_v2 hn_v4

set_option maxHeartbeats 18000000 in
theorem case_75_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_75_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_75 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_75 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_75_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_75
  store_step with CtorSpec.eo_ubv_5fto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_75
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_to_z s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__run_evaluate.case_75 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 75 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_75_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_75_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_75 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_75 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_75_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_ubv_5fto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ubv_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_75
  · simp only [ite_true]
    exact case_75_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_76_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_76_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_76 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_76 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_76_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__run_evaluate.case_76
  store_step with CtorSpec.eo_sbv_5fto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__run_evaluate.case_76
  store_step with ih.eo__24run_5fevaluate s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with ih.eo__24eo_5ftypeof s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v4 hinv2 s2 v4
  store_step with ih.eo__24bv_5fbitwidth s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v5 hinv3 s3 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v6 dropping hinv4 s4
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v2 dropping h_v6 h_v7 he_v8 hinv5 e_v8 s5 v6 v7
  have h_ite_v49 := (show if_140_eo__24run_5fevaluate s6 v8 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_140_eo__24run_5fevaluate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v2 dropping h_v8 v8
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_9 h_v9)
    · ite_branch hbv_9
      store_step with ih.eo__24eo_5ftypeof s6 v2 _ hinv6 h64 (hG.rem hrem) h_v2 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v2 dropping h_v8 v8
      store_step with ih.eo__24bv_5fbitwidth s7 v10 _ hinv7 h64 (hG.rem hrem) h_v10 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s8 1#u32 (-1) (by rfl) hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v2 h_v11 dropping hinv8 s8
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_add s9 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv9 h64 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying h_v2 dropping h_v11 h_v12 he_v13 hinv9 e_v13 s9 v11 v12
      store_step with ih.eo__24eo_5ftypeof s10 v2 _ hinv10 h64 (hG.rem hrem) h_v2 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying h_v2 h_v13 dropping hinv10 s10
      store_step with ih.eo__24bv_5fbitwidth s11 v14 _ hinv11 h64 (hG.rem hrem) h_v14 as ⟨v15, s12, hinv12, h_v15⟩ growing hG carrying h_v2 h_v13 dropping h_v14 hinv11 s11 v14
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s12 1#u32 (-1) (by rfl) hinv12 h64 as ⟨v16, s13, hinv13, h_v16⟩ growing hG carrying h_v2 h_v13 h_v15 dropping hinv12 s12
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_add s13 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv13 h64 as ⟨v17, s14, hinv14, h_v17⟩ growing hG carrying h_v2 h_v13 dropping h_v15 h_v16 he_v17 hinv13 e_v17 s13 v15 v16
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_extract s14 e_v18 (by rw [he_v18]; rfl) h_v2 h_v13 h_v17 hinv14 h64 as ⟨v18, s15, hinv15, h_v18⟩ growing hG carrying h_v2 dropping h_v13 h_v17 he_v18 hinv14 e_v18 s14 v13 v17
      try simp only [num.Integer.from_u32_spec, num.Integer.toInt_ofInt, Std.bind_ok, bitvec.BitVec.new, num.Integer.mod_by_pow2_spec]
      store_step with Store.literal_binary_u32_spec s15 1#u32 0#u32 (1) (0) rfl rfl (by unfold Tree.okBv; norm_num) hinv15 h64 as ⟨v19, s16, hinv16, h_v19⟩ growing hG carrying h_v2 h_v18 dropping hinv15 s15
      step as ⟨e_v20, he_v20⟩
      store_step with Store.builtin_spec_eq s16 e_v20 (by rw [he_v20]; rfl) h_v18 h_v19 hinv16 h64 as ⟨v20, s17, hinv17, h_v20⟩ growing hG carrying h_v2 dropping h_v18 h_v19 he_v20 hinv16 e_v20 s16 v18 v19
      have h_ite_v48 := (show if_139_eo__24run_5fevaluate s17 v20 v2 ⦃ r s' => s'.Inv ∧ s17.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_139_eo__24run_5fevaluate
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s17
        rcases Store.boolean_value_term h_v20 with ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩ | ⟨hx_21, hbv_21⟩
        · ite_branch hbv_21
          store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v21, s18, hinv18, h_v21⟩ growing hG carrying h_v2 dropping h_v20 v20
          step as ⟨e_v22, he_v22⟩
          store_step with Store.builtin_spec_to_z s18 e_v22 (by rw [he_v22]; rfl) h_v21 hinv18 h64 as ⟨v22, s19, hinv19, h_v22⟩ growing hG carrying h_v2 dropping h_v21 he_v22 e_v22 v21
          ite_done hinv19 hG with (eo_ite_true_rep _ hx_21 h_v22)
        · ite_branch hbv_21
          store_step with ih.eo__24run_5fevaluate s17 v2 _ hinv17 h64 (hG.rem hrem) h_v2 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying h_v2 dropping h_v20 v20
          step as ⟨e_v24, he_v24⟩
          store_step with Store.builtin_spec_to_z s18 e_v24 (by rw [he_v24]; rfl) h_v23 hinv18 h64 as ⟨v24, s19, hinv19, h_v24⟩ growing hG carrying h_v2 dropping h_v23 he_v24 e_v24 v23
          store_step with ih.eo__24run_5fevaluate s19 v2 _ hinv19 h64 (hG.rem hrem) h_v2 as ⟨v25, s20, hinv20, h_v25⟩ growing hG carrying h_v2 h_v24 dropping hinv19 s19
          store_step with ih.eo__24eo_5ftypeof s20 v25 _ hinv20 h64 (hG.rem hrem) h_v25 as ⟨v26, s21, hinv21, h_v26⟩ growing hG carrying h_v2 h_v24 dropping h_v25 hinv20 s20 v25
          store_step with ih.eo__24bv_5fbitwidth s21 v26 _ hinv21 h64 (hG.rem hrem) h_v26 as ⟨v27, s22, hinv22, h_v27⟩ growing hG carrying h_v2 h_v24 dropping h_v26 hinv21 s21 v26
          step as ⟨e_v28, he_v28⟩
          store_step with Store.builtin_spec_is_z s22 e_v28 (by rw [he_v28]; rfl) h_v27 hinv22 h64 as ⟨v28, s23, hinv23, h_v28⟩ growing hG carrying h_v2 h_v24 dropping h_v27 he_v28 hinv22 e_v28 s22 v27
          have h_ite_v45 := (show if_138_eo__24run_5fevaluate s23 v28 v2 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_138_eo__24run_5fevaluate
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s23
            rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
            · ite_branch hbv_29
              store_step with ih.eo__24run_5fevaluate s23 v2 _ hinv23 h64 (hG.rem hrem) h_v2 as ⟨v29, s24, hinv24, h_v29⟩ growing hG carrying h_v2 h_v24 dropping h_v28 v28
              store_step with ih.eo__24eo_5ftypeof s24 v29 _ hinv24 h64 (hG.rem hrem) h_v29 as ⟨v30, s25, hinv25, h_v30⟩ growing hG carrying h_v2 h_v24 dropping h_v29 v29
              store_step with ih.eo__24bv_5fbitwidth s25 v30 _ hinv25 h64 (hG.rem hrem) h_v30 as ⟨v31, s26, hinv26, h_v31⟩ growing hG carrying h_v2 h_v24 dropping h_v30 v30
              step as ⟨e_v32, he_v32⟩
              store_step with Store.builtin_spec_is_neg s26 e_v32 (by rw [he_v32]; rfl) h_v31 hinv26 h64 as ⟨v32, s27, hinv27, h_v32⟩ growing hG carrying h_v2 h_v24 dropping h_v31 he_v32 e_v32 v31
              have h_ite_v39 := (show if_137_eo__24run_5fevaluate s27 v32 v2 ⦃ r s' => s'.Inv ∧ s27.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
                unfold if_137_eo__24run_5fevaluate
                have hrem := (hG.rem hrem)
                have hG := Store.Grows.refl s27
                rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
                · ite_branch hbv_33
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s27 0#u32 (0) (by rfl) hinv27 h64 as ⟨v33, s28, hinv28, h_v33⟩ growing hG carrying h_v2 h_v24 dropping h_v32 v32
                  ite_done hinv28 hG with (eo_ite_true_rep _ hx_33 h_v33)
                · ite_branch hbv_33
                  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
                  store_step with Store.literal_int_u32_spec s27 2#u32 (2) (by rfl) hinv27 h64 as ⟨v34, s28, hinv28, h_v34⟩ growing hG carrying h_v2 h_v24 dropping h_v32 v32
                  store_step with ih.eo__24run_5fevaluate s28 v2 _ hinv28 h64 (hG.rem hrem) h_v2 as ⟨v35, s29, hinv29, h_v35⟩ growing hG carrying h_v2 h_v24 h_v34 dropping
                  store_step with ih.eo__24eo_5ftypeof s29 v35 _ hinv29 h64 (hG.rem hrem) h_v35 as ⟨v36, s30, hinv30, h_v36⟩ growing hG carrying h_v2 h_v24 h_v34 dropping h_v35 hinv29 s29 v35
                  store_step with ih.eo__24bv_5fbitwidth s30 v36 _ hinv30 h64 (hG.rem hrem) h_v36 as ⟨v37, s31, hinv31, h_v37⟩ growing hG carrying h_v2 h_v24 h_v34 dropping h_v36 hinv30 s30 v36
                  step as ⟨e_v38, he_v38⟩
                  store_step with Store.builtin_spec_pow s31 e_v38 (by rw [he_v38]; rfl) h_v34 h_v37 hinv31 h64 as ⟨v38, s32, hinv32, h_v38⟩ growing hG carrying h_v2 h_v24 dropping h_v34 h_v37 he_v38 hinv31 e_v38 s31 v34 v37
                  ite_done hinv32 hG with (eo_ite_false_rep _ hx_33 h_v38)
                · ite_branch hbv_33
                  ite_stuck hinv27 hG with hx_33)
              store_step with h_ite_v39 as ⟨v39, s28, hinv28, h_v39⟩ growing hG carrying h_v2 h_v24 dropping h_ite_v39 h_v32 v32
              ite_done hinv28 hG with (eo_ite_true_rep _ hx_29 h_v39)
            · ite_branch hbv_29
              store_step with CtorSpec.eo_int_2epow2.constant s23 hinv23 h64 as ⟨v40, s24, hinv24, h_v40⟩ growing hG carrying h_v2 h_v24 dropping h_v28 v28
              store_step with ih.eo__24run_5fevaluate s24 v2 _ hinv24 h64 (hG.rem hrem) h_v2 as ⟨v41, s25, hinv25, h_v41⟩ growing hG carrying h_v24 h_v40 dropping h_v2 v2
              store_step with ih.eo__24eo_5ftypeof s25 v41 _ hinv25 h64 (hG.rem hrem) h_v41 as ⟨v42, s26, hinv26, h_v42⟩ growing hG carrying h_v24 h_v40 dropping h_v41 v41
              store_step with ih.eo__24bv_5fbitwidth s26 v42 _ hinv26 h64 (hG.rem hrem) h_v42 as ⟨v43, s27, hinv27, h_v43⟩ growing hG carrying h_v24 h_v40 dropping h_v42 v42
              store_step with Store.apply_mk_rep s27 v40 v43 _ _ hinv27 h64 h_v40 h_v43 as ⟨v44, s28, hinv28, h_v44⟩ growing hG carrying h_v24 dropping h_v40 h_v43 hinv27 s27 v40 v43
              ite_done hinv28 hG with (eo_ite_false_rep _ hx_29 h_v44)
            · ite_branch hbv_29
              ite_stuck hinv23 hG with hx_29)
          store_step with h_ite_v45 as ⟨v45, s24, hinv24, h_v45⟩ growing hG carrying h_v24 dropping h_ite_v45 h_v2 h_v28 hinv23 s23 v2 v28
          step as ⟨e_v46, he_v46⟩
          store_step with Store.builtin_spec_neg s24 e_v46 (by rw [he_v46]; rfl) h_v45 hinv24 h64 as ⟨v46, s25, hinv25, h_v46⟩ growing hG carrying h_v24 dropping h_v45 he_v46 hinv24 e_v46 s24 v45
          step as ⟨e_v47, he_v47⟩
          store_step with Store.builtin_spec_add s25 e_v47 (by rw [he_v47]; rfl) h_v24 h_v46 hinv25 h64 as ⟨v47, s26, hinv26, h_v47⟩ growing hG carrying dropping h_v24 h_v46 he_v47 hinv25 e_v47 s25 v24 v46
          ite_done hinv26 hG with (eo_ite_false_rep _ hx_21 h_v47)
        · ite_branch hbv_21
          ite_stuck hinv17 hG with hx_21)
      store_step with h_ite_v48 as ⟨v48, s18, hinv18, h_v48⟩ growing hG carrying dropping h_ite_v48 h_v2 h_v20 hinv17 s17 v2 v20
      ite_done hinv18 hG with (eo_ite_false_rep _ hx_9 h_v48)
    · ite_branch hbv_9
      ite_stuck hinv6 hG with hx_9)
  store_step with h_ite_v49 as ⟨v49, s7, hinv7, h_v49⟩ growing hG carrying dropping h_ite_v49 h_v2 h_v8 hinv6 s6 v2 v8
  case_done hinv7 hG with h_v49 in EoCases.__run_evaluate.case_76 using hn_a0 hn_v1 hn_v2

set_option maxHeartbeats 18000000 in
/-- Case 76 of `$run_evaluate`, called behind the test of its first pattern. -/
theorem try_76_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_76_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_76 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_76 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_76_eo__24run_5fevaluate
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_sbv_5fto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.sbv_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__run_evaluate.case_76
  · simp only [ite_true]
    exact case_76_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

set_option maxHeartbeats 18000000 in
theorem case_77_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_77_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__run_evaluate.case_77 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_77 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_77_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__run_evaluate.case_77 using hn_a0

set_option maxHeartbeats 18000000 in
theorem cases_0_0_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_0 x_a0 = none ∧ EoCases.__run_evaluate.case_1 x_a0 = none ∧ EoCases.__run_evaluate.case_2 x_a0 = none ∧ EoCases.__run_evaluate.case_3 x_a0 = none ∧ EoCases.__run_evaluate.case_4 x_a0 = none ∧ EoCases.__run_evaluate.case_5 x_a0 = none ∧ EoCases.__run_evaluate.case_6 x_a0 = none ∧ EoCases.__run_evaluate.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_0_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [] ++ [EoCases.__run_evaluate.case_0 x_a0] ++ [EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with try_1_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0] ++ [EoCases.__run_evaluate.case_1 x_a0] ++ [EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with try_2_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0] ++ [EoCases.__run_evaluate.case_2 x_a0] ++ [EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with try_3_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0] ++ [EoCases.__run_evaluate.case_3 x_a0] ++ [EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_step with try_4_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0] ++ [EoCases.__run_evaluate.case_4 x_a0] ++ [EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with try_5_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0] ++ [EoCases.__run_evaluate.case_5 x_a0] ++ [EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with try_6_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0] ++ [EoCases.__run_evaluate.case_6 x_a0] ++ [EoCases.__run_evaluate.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with try_7_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0] ++ [EoCases.__run_evaluate.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_1_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_8 x_a0 = none ∧ EoCases.__run_evaluate.case_9 x_a0 = none ∧ EoCases.__run_evaluate.case_10 x_a0 = none ∧ EoCases.__run_evaluate.case_11 x_a0 = none ∧ EoCases.__run_evaluate.case_12 x_a0 = none ∧ EoCases.__run_evaluate.case_13 x_a0 = none ∧ EoCases.__run_evaluate.case_14 x_a0 = none ∧ EoCases.__run_evaluate.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_8_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [] ++ [EoCases.__run_evaluate.case_8 x_a0] ++ [EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with try_9_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0] ++ [EoCases.__run_evaluate.case_9 x_a0] ++ [EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with try_10_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0] ++ [EoCases.__run_evaluate.case_10 x_a0] ++ [EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with try_11_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0] ++ [EoCases.__run_evaluate.case_11 x_a0] ++ [EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_step with try_12_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0] ++ [EoCases.__run_evaluate.case_12 x_a0] ++ [EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11
  group_step with try_13_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0] ++ [EoCases.__run_evaluate.case_13 x_a0] ++ [EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with try_14_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0] ++ [EoCases.__run_evaluate.case_14 x_a0] ++ [EoCases.__run_evaluate.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with try_15_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] = [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0] ++ [EoCases.__run_evaluate.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_2_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_16 x_a0 = none ∧ EoCases.__run_evaluate.case_17 x_a0 = none ∧ EoCases.__run_evaluate.case_18 x_a0 = none ∧ EoCases.__run_evaluate.case_19 x_a0 = none ∧ EoCases.__run_evaluate.case_20 x_a0 = none ∧ EoCases.__run_evaluate.case_21 x_a0 = none ∧ EoCases.__run_evaluate.case_22 x_a0 = none ∧ EoCases.__run_evaluate.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_16_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [] ++ [EoCases.__run_evaluate.case_16 x_a0] ++ [EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_16⟩ using hn_a0
  group_step with try_17_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0] ++ [EoCases.__run_evaluate.case_17 x_a0] ++ [EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_17⟩ using hn_a0 hl_16
  group_step with try_18_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0] ++ [EoCases.__run_evaluate.case_18 x_a0] ++ [EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_18⟩ using hn_a0 hl_16 hl_17
  group_step with try_19_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0] ++ [EoCases.__run_evaluate.case_19 x_a0] ++ [EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_19⟩ using hn_a0 hl_16 hl_17 hl_18
  group_step with try_20_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0] ++ [EoCases.__run_evaluate.case_20 x_a0] ++ [EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_20⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19
  group_step with try_21_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0] ++ [EoCases.__run_evaluate.case_21 x_a0] ++ [EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_21⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20
  group_step with try_22_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0] ++ [EoCases.__run_evaluate.case_22 x_a0] ++ [EoCases.__run_evaluate.case_23 x_a0] from rfl)
    otherwise ⟨hl_22⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21
  group_step with try_23_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] = [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0] ++ [EoCases.__run_evaluate.case_23 x_a0] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22
  group_none hinv8 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_3_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_3_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_24 x_a0 = none ∧ EoCases.__run_evaluate.case_25 x_a0 = none ∧ EoCases.__run_evaluate.case_26 x_a0 = none ∧ EoCases.__run_evaluate.case_27 x_a0 = none ∧ EoCases.__run_evaluate.case_28 x_a0 = none ∧ EoCases.__run_evaluate.case_29 x_a0 = none ∧ EoCases.__run_evaluate.case_30 x_a0 = none ∧ EoCases.__run_evaluate.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_24_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [] ++ [EoCases.__run_evaluate.case_24 x_a0] ++ [EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_24⟩ using hn_a0
  group_step with try_25_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0] ++ [EoCases.__run_evaluate.case_25 x_a0] ++ [EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_25⟩ using hn_a0 hl_24
  group_step with try_26_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0] ++ [EoCases.__run_evaluate.case_26 x_a0] ++ [EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_26⟩ using hn_a0 hl_24 hl_25
  group_step with try_27_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0] ++ [EoCases.__run_evaluate.case_27 x_a0] ++ [EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_27⟩ using hn_a0 hl_24 hl_25 hl_26
  group_step with try_28_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0] ++ [EoCases.__run_evaluate.case_28 x_a0] ++ [EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_28⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27
  group_step with try_29_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0] ++ [EoCases.__run_evaluate.case_29 x_a0] ++ [EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_29⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28
  group_step with try_30_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0] ++ [EoCases.__run_evaluate.case_30 x_a0] ++ [EoCases.__run_evaluate.case_31 x_a0] from rfl)
    otherwise ⟨hl_30⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29
  group_step with try_31_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] = [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0] ++ [EoCases.__run_evaluate.case_31 x_a0] ++ [] from rfl)
    otherwise ⟨hl_31⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30
  group_none hinv8 hG with ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_4_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_4_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_32 x_a0 = none ∧ EoCases.__run_evaluate.case_33 x_a0 = none ∧ EoCases.__run_evaluate.case_34 x_a0 = none ∧ EoCases.__run_evaluate.case_35 x_a0 = none ∧ EoCases.__run_evaluate.case_36 x_a0 = none ∧ EoCases.__run_evaluate.case_37 x_a0 = none ∧ EoCases.__run_evaluate.case_38 x_a0 = none ∧ EoCases.__run_evaluate.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_32_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [] ++ [EoCases.__run_evaluate.case_32 x_a0] ++ [EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_32⟩ using hn_a0
  group_step with try_33_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0] ++ [EoCases.__run_evaluate.case_33 x_a0] ++ [EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_33⟩ using hn_a0 hl_32
  group_step with try_34_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0] ++ [EoCases.__run_evaluate.case_34 x_a0] ++ [EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_34⟩ using hn_a0 hl_32 hl_33
  group_step with try_35_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0] ++ [EoCases.__run_evaluate.case_35 x_a0] ++ [EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_35⟩ using hn_a0 hl_32 hl_33 hl_34
  group_step with try_36_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0] ++ [EoCases.__run_evaluate.case_36 x_a0] ++ [EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_36⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35
  group_step with try_37_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0] ++ [EoCases.__run_evaluate.case_37 x_a0] ++ [EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_37⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36
  group_step with try_38_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0] ++ [EoCases.__run_evaluate.case_38 x_a0] ++ [EoCases.__run_evaluate.case_39 x_a0] from rfl)
    otherwise ⟨hl_38⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37
  group_step with try_39_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] = [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0] ++ [EoCases.__run_evaluate.case_39 x_a0] ++ [] from rfl)
    otherwise ⟨hl_39⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38
  group_none hinv8 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_5_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_5_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_40 x_a0 = none ∧ EoCases.__run_evaluate.case_41 x_a0 = none ∧ EoCases.__run_evaluate.case_42 x_a0 = none ∧ EoCases.__run_evaluate.case_43 x_a0 = none ∧ EoCases.__run_evaluate.case_44 x_a0 = none ∧ EoCases.__run_evaluate.case_45 x_a0 = none ∧ EoCases.__run_evaluate.case_46 x_a0 = none ∧ EoCases.__run_evaluate.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_40_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [] ++ [EoCases.__run_evaluate.case_40 x_a0] ++ [EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_40⟩ using hn_a0
  group_step with try_41_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0] ++ [EoCases.__run_evaluate.case_41 x_a0] ++ [EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_41⟩ using hn_a0 hl_40
  group_step with try_42_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0] ++ [EoCases.__run_evaluate.case_42 x_a0] ++ [EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_42⟩ using hn_a0 hl_40 hl_41
  group_step with try_43_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0] ++ [EoCases.__run_evaluate.case_43 x_a0] ++ [EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_43⟩ using hn_a0 hl_40 hl_41 hl_42
  group_step with try_44_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0] ++ [EoCases.__run_evaluate.case_44 x_a0] ++ [EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_44⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43
  group_step with try_45_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0] ++ [EoCases.__run_evaluate.case_45 x_a0] ++ [EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_45⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44
  group_step with try_46_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0] ++ [EoCases.__run_evaluate.case_46 x_a0] ++ [EoCases.__run_evaluate.case_47 x_a0] from rfl)
    otherwise ⟨hl_46⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45
  group_step with try_47_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] = [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0] ++ [EoCases.__run_evaluate.case_47 x_a0] ++ [] from rfl)
    otherwise ⟨hl_47⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46
  group_none hinv8 hG with ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_6_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_6_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_48 x_a0 = none ∧ EoCases.__run_evaluate.case_49 x_a0 = none ∧ EoCases.__run_evaluate.case_50 x_a0 = none ∧ EoCases.__run_evaluate.case_51 x_a0 = none ∧ EoCases.__run_evaluate.case_52 x_a0 = none ∧ EoCases.__run_evaluate.case_53 x_a0 = none ∧ EoCases.__run_evaluate.case_54 x_a0 = none ∧ EoCases.__run_evaluate.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_48_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [] ++ [EoCases.__run_evaluate.case_48 x_a0] ++ [EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_48⟩ using hn_a0
  group_step with try_49_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0] ++ [EoCases.__run_evaluate.case_49 x_a0] ++ [EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_49⟩ using hn_a0 hl_48
  group_step with try_50_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0] ++ [EoCases.__run_evaluate.case_50 x_a0] ++ [EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_50⟩ using hn_a0 hl_48 hl_49
  group_step with try_51_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0] ++ [EoCases.__run_evaluate.case_51 x_a0] ++ [EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_51⟩ using hn_a0 hl_48 hl_49 hl_50
  group_step with try_52_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0] ++ [EoCases.__run_evaluate.case_52 x_a0] ++ [EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_52⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51
  group_step with try_53_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0] ++ [EoCases.__run_evaluate.case_53 x_a0] ++ [EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_53⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52
  group_step with try_54_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0] ++ [EoCases.__run_evaluate.case_54 x_a0] ++ [EoCases.__run_evaluate.case_55 x_a0] from rfl)
    otherwise ⟨hl_54⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53
  group_step with try_55_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] = [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0] ++ [EoCases.__run_evaluate.case_55 x_a0] ++ [] from rfl)
    otherwise ⟨hl_55⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54
  group_none hinv8 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_7_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_7_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_56 x_a0 = none ∧ EoCases.__run_evaluate.case_57 x_a0 = none ∧ EoCases.__run_evaluate.case_58 x_a0 = none ∧ EoCases.__run_evaluate.case_59 x_a0 = none ∧ EoCases.__run_evaluate.case_60 x_a0 = none ∧ EoCases.__run_evaluate.case_61 x_a0 = none ∧ EoCases.__run_evaluate.case_62 x_a0 = none ∧ EoCases.__run_evaluate.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_7_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_56_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [] ++ [EoCases.__run_evaluate.case_56 x_a0] ++ [EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_56⟩ using hn_a0
  group_step with try_57_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0] ++ [EoCases.__run_evaluate.case_57 x_a0] ++ [EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_57⟩ using hn_a0 hl_56
  group_step with case_58_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0] ++ [EoCases.__run_evaluate.case_58 x_a0] ++ [EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_58⟩ using hn_a0 hl_56 hl_57
  group_step with try_59_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0] ++ [EoCases.__run_evaluate.case_59 x_a0] ++ [EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_59⟩ using hn_a0 hl_56 hl_57 hl_58
  group_step with try_60_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0] ++ [EoCases.__run_evaluate.case_60 x_a0] ++ [EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_60⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59
  group_step with try_61_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0] ++ [EoCases.__run_evaluate.case_61 x_a0] ++ [EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_61⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60
  group_step with try_62_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0] ++ [EoCases.__run_evaluate.case_62 x_a0] ++ [EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_62⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61
  group_step with try_63_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0] ++ [EoCases.__run_evaluate.case_63 x_a0] ++ [] from rfl)
    otherwise ⟨hl_63⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62
  group_none hinv8 hG with ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_8_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_8_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_64 x_a0 = none ∧ EoCases.__run_evaluate.case_65 x_a0 = none ∧ EoCases.__run_evaluate.case_66 x_a0 = none ∧ EoCases.__run_evaluate.case_67 x_a0 = none ∧ EoCases.__run_evaluate.case_68 x_a0 = none ∧ EoCases.__run_evaluate.case_69 x_a0 = none ∧ EoCases.__run_evaluate.case_70 x_a0 = none ∧ EoCases.__run_evaluate.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_8_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with try_64_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [] ++ [EoCases.__run_evaluate.case_64 x_a0] ++ [EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_64⟩ using hn_a0
  group_step with try_65_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0] ++ [EoCases.__run_evaluate.case_65 x_a0] ++ [EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_65⟩ using hn_a0 hl_64
  group_step with try_66_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0] ++ [EoCases.__run_evaluate.case_66 x_a0] ++ [EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_66⟩ using hn_a0 hl_64 hl_65
  group_step with try_67_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0] ++ [EoCases.__run_evaluate.case_67 x_a0] ++ [EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_67⟩ using hn_a0 hl_64 hl_65 hl_66
  group_step with try_68_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0] ++ [EoCases.__run_evaluate.case_68 x_a0] ++ [EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_68⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67
  group_step with try_69_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0] ++ [EoCases.__run_evaluate.case_69 x_a0] ++ [EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_69⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68
  group_step with case_70_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0] ++ [EoCases.__run_evaluate.case_70 x_a0] ++ [EoCases.__run_evaluate.case_71 x_a0] from rfl)
    otherwise ⟨hl_70⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69
  group_step with case_71_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0] ++ [EoCases.__run_evaluate.case_71 x_a0] ++ [] from rfl)
    otherwise ⟨hl_71⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70
  group_none hinv8 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71⟩

set_option maxHeartbeats 18000000 in
theorem cases_0_9_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_9_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_72 x_a0 = none ∧ EoCases.__run_evaluate.case_73 x_a0 = none ∧ EoCases.__run_evaluate.case_74 x_a0 = none ∧ EoCases.__run_evaluate.case_75 x_a0 = none ∧ EoCases.__run_evaluate.case_76 x_a0 = none ∧ EoCases.__run_evaluate.case_77 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_9_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with case_72_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [] ++ [EoCases.__run_evaluate.case_72 x_a0] ++ [EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_72⟩ using hn_a0
  group_step with try_73_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_72 x_a0] ++ [EoCases.__run_evaluate.case_73 x_a0] ++ [EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_73⟩ using hn_a0 hl_72
  group_step with case_74_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0] ++ [EoCases.__run_evaluate.case_74 x_a0] ++ [EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_74⟩ using hn_a0 hl_72 hl_73
  group_step with try_75_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0] ++ [EoCases.__run_evaluate.case_75 x_a0] ++ [EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_75⟩ using hn_a0 hl_72 hl_73 hl_74
  group_step with try_76_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0] ++ [EoCases.__run_evaluate.case_76 x_a0] ++ [EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_76⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75
  group_step with case_77_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0] ++ [EoCases.__run_evaluate.case_77 x_a0] ++ [] from rfl)
    otherwise ⟨hl_77⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75 hl_76
  group_none hinv6 hG with ⟨hl_72, hl_73, hl_74, hl_75, hl_76, hl_77⟩

set_option maxHeartbeats 18000000 in
theorem cases_1_0_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_1_0_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_0 x_a0 = none ∧ EoCases.__run_evaluate.case_1 x_a0 = none ∧ EoCases.__run_evaluate.case_2 x_a0 = none ∧ EoCases.__run_evaluate.case_3 x_a0 = none ∧ EoCases.__run_evaluate.case_4 x_a0 = none ∧ EoCases.__run_evaluate.case_5 x_a0 = none ∧ EoCases.__run_evaluate.case_6 x_a0 = none ∧ EoCases.__run_evaluate.case_7 x_a0 = none ∧ EoCases.__run_evaluate.case_8 x_a0 = none ∧ EoCases.__run_evaluate.case_9 x_a0 = none ∧ EoCases.__run_evaluate.case_10 x_a0 = none ∧ EoCases.__run_evaluate.case_11 x_a0 = none ∧ EoCases.__run_evaluate.case_12 x_a0 = none ∧ EoCases.__run_evaluate.case_13 x_a0 = none ∧ EoCases.__run_evaluate.case_14 x_a0 = none ∧ EoCases.__run_evaluate.case_15 x_a0 = none ∧ EoCases.__run_evaluate.case_16 x_a0 = none ∧ EoCases.__run_evaluate.case_17 x_a0 = none ∧ EoCases.__run_evaluate.case_18 x_a0 = none ∧ EoCases.__run_evaluate.case_19 x_a0 = none ∧ EoCases.__run_evaluate.case_20 x_a0 = none ∧ EoCases.__run_evaluate.case_21 x_a0 = none ∧ EoCases.__run_evaluate.case_22 x_a0 = none ∧ EoCases.__run_evaluate.case_23 x_a0 = none ∧ EoCases.__run_evaluate.case_24 x_a0 = none ∧ EoCases.__run_evaluate.case_25 x_a0 = none ∧ EoCases.__run_evaluate.case_26 x_a0 = none ∧ EoCases.__run_evaluate.case_27 x_a0 = none ∧ EoCases.__run_evaluate.case_28 x_a0 = none ∧ EoCases.__run_evaluate.case_29 x_a0 = none ∧ EoCases.__run_evaluate.case_30 x_a0 = none ∧ EoCases.__run_evaluate.case_31 x_a0 = none ∧ EoCases.__run_evaluate.case_32 x_a0 = none ∧ EoCases.__run_evaluate.case_33 x_a0 = none ∧ EoCases.__run_evaluate.case_34 x_a0 = none ∧ EoCases.__run_evaluate.case_35 x_a0 = none ∧ EoCases.__run_evaluate.case_36 x_a0 = none ∧ EoCases.__run_evaluate.case_37 x_a0 = none ∧ EoCases.__run_evaluate.case_38 x_a0 = none ∧ EoCases.__run_evaluate.case_39 x_a0 = none ∧ EoCases.__run_evaluate.case_40 x_a0 = none ∧ EoCases.__run_evaluate.case_41 x_a0 = none ∧ EoCases.__run_evaluate.case_42 x_a0 = none ∧ EoCases.__run_evaluate.case_43 x_a0 = none ∧ EoCases.__run_evaluate.case_44 x_a0 = none ∧ EoCases.__run_evaluate.case_45 x_a0 = none ∧ EoCases.__run_evaluate.case_46 x_a0 = none ∧ EoCases.__run_evaluate.case_47 x_a0 = none ∧ EoCases.__run_evaluate.case_48 x_a0 = none ∧ EoCases.__run_evaluate.case_49 x_a0 = none ∧ EoCases.__run_evaluate.case_50 x_a0 = none ∧ EoCases.__run_evaluate.case_51 x_a0 = none ∧ EoCases.__run_evaluate.case_52 x_a0 = none ∧ EoCases.__run_evaluate.case_53 x_a0 = none ∧ EoCases.__run_evaluate.case_54 x_a0 = none ∧ EoCases.__run_evaluate.case_55 x_a0 = none ∧ EoCases.__run_evaluate.case_56 x_a0 = none ∧ EoCases.__run_evaluate.case_57 x_a0 = none ∧ EoCases.__run_evaluate.case_58 x_a0 = none ∧ EoCases.__run_evaluate.case_59 x_a0 = none ∧ EoCases.__run_evaluate.case_60 x_a0 = none ∧ EoCases.__run_evaluate.case_61 x_a0 = none ∧ EoCases.__run_evaluate.case_62 x_a0 = none ∧ EoCases.__run_evaluate.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_0_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with cases_0_0_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [] ++ [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] ++ [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0
  group_step with cases_0_1_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0] ++ [EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] ++ [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  group_step with cases_0_2_eo__24run_5fevaluate_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0] ++ [EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] ++ [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15
  group_step with cases_0_3_eo__24run_5fevaluate_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0] ++ [EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] ++ [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23
  group_step with cases_0_4_eo__24run_5fevaluate_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0] ++ [EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] ++ [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31
  group_step with cases_0_5_eo__24run_5fevaluate_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0] ++ [EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] ++ [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39
  group_step with cases_0_6_eo__24run_5fevaluate_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0] ++ [EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] ++ [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] from rfl)
    otherwise ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47
  group_step with cases_0_7_eo__24run_5fevaluate_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0] ++ [EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] ++ [] from rfl)
    otherwise ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15, hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31, hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39, hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47, hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55, hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

set_option maxHeartbeats 18000000 in
theorem cases_1_1_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_1_1_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__run_evaluate.case_64 x_a0 = none ∧ EoCases.__run_evaluate.case_65 x_a0 = none ∧ EoCases.__run_evaluate.case_66 x_a0 = none ∧ EoCases.__run_evaluate.case_67 x_a0 = none ∧ EoCases.__run_evaluate.case_68 x_a0 = none ∧ EoCases.__run_evaluate.case_69 x_a0 = none ∧ EoCases.__run_evaluate.case_70 x_a0 = none ∧ EoCases.__run_evaluate.case_71 x_a0 = none ∧ EoCases.__run_evaluate.case_72 x_a0 = none ∧ EoCases.__run_evaluate.case_73 x_a0 = none ∧ EoCases.__run_evaluate.case_74 x_a0 = none ∧ EoCases.__run_evaluate.case_75 x_a0 = none ∧ EoCases.__run_evaluate.case_76 x_a0 = none ∧ EoCases.__run_evaluate.case_77 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_1_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  group_step with cases_0_8_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [] ++ [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] ++ [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71⟩ using hn_a0
  group_step with cases_0_9_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0] ++ [EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] ++ [] from rfl)
    otherwise ⟨hl_72, hl_73, hl_74, hl_75, hl_76, hl_77⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70 hl_71
  group_none hinv2 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71, hl_72, hl_73, hl_74, hl_75, hl_76, hl_77⟩

set_option maxHeartbeats 18000000 in
/-- logos's `__run_evaluate` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24run_5fevaluate.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __run_evaluate x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0, EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] HasStuck.stuck) := by
  logos_eq_large

set_option maxHeartbeats 18000000 in
theorem body_eo__24run_5fevaluate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24run_5fevaluate s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__run_evaluate x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24run_5fevaluate.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24run_5fevaluate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_1_0_eo__24run_5fevaluate_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0, EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [] ++ [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] ++ [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15, hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31, hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39, hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47, hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55, hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩ using hn_a0
  body_group_step with cases_1_1_eo__24run_5fevaluate_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0, EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] = [EoCases.__run_evaluate.case_0 x_a0, EoCases.__run_evaluate.case_1 x_a0, EoCases.__run_evaluate.case_2 x_a0, EoCases.__run_evaluate.case_3 x_a0, EoCases.__run_evaluate.case_4 x_a0, EoCases.__run_evaluate.case_5 x_a0, EoCases.__run_evaluate.case_6 x_a0, EoCases.__run_evaluate.case_7 x_a0, EoCases.__run_evaluate.case_8 x_a0, EoCases.__run_evaluate.case_9 x_a0, EoCases.__run_evaluate.case_10 x_a0, EoCases.__run_evaluate.case_11 x_a0, EoCases.__run_evaluate.case_12 x_a0, EoCases.__run_evaluate.case_13 x_a0, EoCases.__run_evaluate.case_14 x_a0, EoCases.__run_evaluate.case_15 x_a0, EoCases.__run_evaluate.case_16 x_a0, EoCases.__run_evaluate.case_17 x_a0, EoCases.__run_evaluate.case_18 x_a0, EoCases.__run_evaluate.case_19 x_a0, EoCases.__run_evaluate.case_20 x_a0, EoCases.__run_evaluate.case_21 x_a0, EoCases.__run_evaluate.case_22 x_a0, EoCases.__run_evaluate.case_23 x_a0, EoCases.__run_evaluate.case_24 x_a0, EoCases.__run_evaluate.case_25 x_a0, EoCases.__run_evaluate.case_26 x_a0, EoCases.__run_evaluate.case_27 x_a0, EoCases.__run_evaluate.case_28 x_a0, EoCases.__run_evaluate.case_29 x_a0, EoCases.__run_evaluate.case_30 x_a0, EoCases.__run_evaluate.case_31 x_a0, EoCases.__run_evaluate.case_32 x_a0, EoCases.__run_evaluate.case_33 x_a0, EoCases.__run_evaluate.case_34 x_a0, EoCases.__run_evaluate.case_35 x_a0, EoCases.__run_evaluate.case_36 x_a0, EoCases.__run_evaluate.case_37 x_a0, EoCases.__run_evaluate.case_38 x_a0, EoCases.__run_evaluate.case_39 x_a0, EoCases.__run_evaluate.case_40 x_a0, EoCases.__run_evaluate.case_41 x_a0, EoCases.__run_evaluate.case_42 x_a0, EoCases.__run_evaluate.case_43 x_a0, EoCases.__run_evaluate.case_44 x_a0, EoCases.__run_evaluate.case_45 x_a0, EoCases.__run_evaluate.case_46 x_a0, EoCases.__run_evaluate.case_47 x_a0, EoCases.__run_evaluate.case_48 x_a0, EoCases.__run_evaluate.case_49 x_a0, EoCases.__run_evaluate.case_50 x_a0, EoCases.__run_evaluate.case_51 x_a0, EoCases.__run_evaluate.case_52 x_a0, EoCases.__run_evaluate.case_53 x_a0, EoCases.__run_evaluate.case_54 x_a0, EoCases.__run_evaluate.case_55 x_a0, EoCases.__run_evaluate.case_56 x_a0, EoCases.__run_evaluate.case_57 x_a0, EoCases.__run_evaluate.case_58 x_a0, EoCases.__run_evaluate.case_59 x_a0, EoCases.__run_evaluate.case_60 x_a0, EoCases.__run_evaluate.case_61 x_a0, EoCases.__run_evaluate.case_62 x_a0, EoCases.__run_evaluate.case_63 x_a0] ++ [EoCases.__run_evaluate.case_64 x_a0, EoCases.__run_evaluate.case_65 x_a0, EoCases.__run_evaluate.case_66 x_a0, EoCases.__run_evaluate.case_67 x_a0, EoCases.__run_evaluate.case_68 x_a0, EoCases.__run_evaluate.case_69 x_a0, EoCases.__run_evaluate.case_70 x_a0, EoCases.__run_evaluate.case_71 x_a0, EoCases.__run_evaluate.case_72 x_a0, EoCases.__run_evaluate.case_73 x_a0, EoCases.__run_evaluate.case_74 x_a0, EoCases.__run_evaluate.case_75 x_a0, EoCases.__run_evaluate.case_76 x_a0, EoCases.__run_evaluate.case_77 x_a0] ++ [] from rfl)
    otherwise ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71, hl_72, hl_73, hl_74, hl_75, hl_76, hl_77⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62 hl_63
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62 hl_63 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70 hl_71 hl_72 hl_73 hl_74 hl_75 hl_76 hl_77 in EoCases.__run_evaluate.case_0 EoCases.__run_evaluate.case_1 EoCases.__run_evaluate.case_2 EoCases.__run_evaluate.case_3 EoCases.__run_evaluate.case_4 EoCases.__run_evaluate.case_5 EoCases.__run_evaluate.case_6 EoCases.__run_evaluate.case_7 EoCases.__run_evaluate.case_8 EoCases.__run_evaluate.case_9 EoCases.__run_evaluate.case_10 EoCases.__run_evaluate.case_11 EoCases.__run_evaluate.case_12 EoCases.__run_evaluate.case_13 EoCases.__run_evaluate.case_14 EoCases.__run_evaluate.case_15 EoCases.__run_evaluate.case_16 EoCases.__run_evaluate.case_17 EoCases.__run_evaluate.case_18 EoCases.__run_evaluate.case_19 EoCases.__run_evaluate.case_20 EoCases.__run_evaluate.case_21 EoCases.__run_evaluate.case_22 EoCases.__run_evaluate.case_23 EoCases.__run_evaluate.case_24 EoCases.__run_evaluate.case_25 EoCases.__run_evaluate.case_26 EoCases.__run_evaluate.case_27 EoCases.__run_evaluate.case_28 EoCases.__run_evaluate.case_29 EoCases.__run_evaluate.case_30 EoCases.__run_evaluate.case_31 EoCases.__run_evaluate.case_32 EoCases.__run_evaluate.case_33 EoCases.__run_evaluate.case_34 EoCases.__run_evaluate.case_35 EoCases.__run_evaluate.case_36 EoCases.__run_evaluate.case_37 EoCases.__run_evaluate.case_38 EoCases.__run_evaluate.case_39 EoCases.__run_evaluate.case_40 EoCases.__run_evaluate.case_41 EoCases.__run_evaluate.case_42 EoCases.__run_evaluate.case_43 EoCases.__run_evaluate.case_44 EoCases.__run_evaluate.case_45 EoCases.__run_evaluate.case_46 EoCases.__run_evaluate.case_47 EoCases.__run_evaluate.case_48 EoCases.__run_evaluate.case_49 EoCases.__run_evaluate.case_50 EoCases.__run_evaluate.case_51 EoCases.__run_evaluate.case_52 EoCases.__run_evaluate.case_53 EoCases.__run_evaluate.case_54 EoCases.__run_evaluate.case_55 EoCases.__run_evaluate.case_56 EoCases.__run_evaluate.case_57 EoCases.__run_evaluate.case_58 EoCases.__run_evaluate.case_59 EoCases.__run_evaluate.case_60 EoCases.__run_evaluate.case_61 EoCases.__run_evaluate.case_62 EoCases.__run_evaluate.case_63 EoCases.__run_evaluate.case_64 EoCases.__run_evaluate.case_65 EoCases.__run_evaluate.case_66 EoCases.__run_evaluate.case_67 EoCases.__run_evaluate.case_68 EoCases.__run_evaluate.case_69 EoCases.__run_evaluate.case_70 EoCases.__run_evaluate.case_71 EoCases.__run_evaluate.case_72 EoCases.__run_evaluate.case_73 EoCases.__run_evaluate.case_74 EoCases.__run_evaluate.case_75 EoCases.__run_evaluate.case_76 EoCases.__run_evaluate.case_77

set_option maxHeartbeats 18000000 in
theorem eo__24run_5fevaluate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24run_5fevaluate.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24run_5fevaluate
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 1004#u32 _ [a0] rfl
    (fun s1 => body_eo__24run_5fevaluate s1 a0) (fun s' t => Represents.rep s' t (__run_evaluate x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_1004 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_1004 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24run_5fevaluate_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
