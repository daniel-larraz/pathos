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

theorem case_505_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_505_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_505_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5flen_5foob2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_len_oob2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_505
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5flen_5foob2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_505
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_505
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_505
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 hinv2 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_505
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_505 using hn_v24 hn_v26

theorem case_506_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_506_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_506_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5ffind_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_find_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_506
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5ffind_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_506
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_506
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_506
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v18 h_v19 dropping h_a3 h_v10 h_v13 h_v16 h_v9 hinv2 s2 v10 v13 v16 v9
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_506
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
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp s9 v2 v5 v8 v22 v24 v26 _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v22 h_v24 h_v26 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying dropping h_v2 h_v22 h_v24 h_v26 h_v5 h_v8 hinv9 s9 v2 v22 v24 v26 v5 v8
  case_done hinv10 hG with h_v27 in EoCases.__eo_cmd_step_proven.case_506 using hn_v21 hn_v23 hn_v25

theorem case_507_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_507_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_507_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5feq_5firr as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_eq_irr) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_507
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5feq_5firr.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_507
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_507
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_507
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v21 h_v22 dropping h_a3 h_v12 h_v13 h_v16 h_v19 hinv2 s2 v12 v13 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_507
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
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr s9 v2 v5 v8 v11 v25 v27 v29 _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v25 h_v27 h_v29 as ⟨v30, s10, hinv10, h_v30⟩ growing hG carrying dropping h_v11 h_v2 h_v25 h_v27 h_v29 h_v5 h_v8 hinv9 s9 v11 v2 v25 v27 v29 v5 v8
  case_done hinv10 hG with h_v30 in EoCases.__eo_cmd_step_proven.case_507 using hn_v24 hn_v26 hn_v28

theorem case_508_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_508_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_508_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fre_5foob as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_re_oob) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_508
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fre_5foob.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_508
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_508
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_508
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_508
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_508
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_508
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_508
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_508 using hn_v15

theorem case_509_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_509_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_509_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fre_5foob2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_re_oob2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_509
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fre_5foob2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_509
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_509
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_509
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_509
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_509
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_509
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_509
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_509 using hn_v15

theorem case_510_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_510_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_510_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fre_5fnone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_re_none) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_510
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fre_5fnone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_510
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_510
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_510
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_510
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_510
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_510 using

theorem case_511_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_511_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_511_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fre_5femp_5fre as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_re_emp_re) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_511
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fre_5femp_5fre.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_511
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_511
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_511
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v18 h_v19 dropping h_a3 h_v10 h_v13 h_v16 h_v9 hinv2 s2 v10 v13 v16 v9
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_511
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
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre s9 v2 v5 v8 v22 v24 v26 _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v22 h_v24 h_v26 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying dropping h_v2 h_v22 h_v24 h_v26 h_v5 h_v8 hinv9 s9 v2 v22 v24 v26 v5 v8
  case_done hinv10 hG with h_v27 in EoCases.__eo_cmd_step_proven.case_511 using hn_v21 hn_v23 hn_v25

theorem case_512_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_512_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_512_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5flower_5fconcat as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_lower_concat) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_512
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5flower_5fconcat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_512
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_512
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_512
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_512
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_512
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_512
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_512 using

theorem case_513_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_513_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_513_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fupper_5fconcat as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_upper_concat) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_513
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fupper_5fconcat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_513
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_513
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_513
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_513
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_513
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_513
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_513 using

theorem case_514_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_514_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_514_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5flower_5fupper as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_lower_upper) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_514
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5flower_5fupper.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_514
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_514
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_514
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_514
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_514 using

theorem case_515_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_515_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_515_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5flower_5fidem as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_lower_idem) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_515
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5flower_5fidem.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_515
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_515
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_515
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_515
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dlower_2didem s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_515 using

theorem case_516_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_516_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_516_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fupper_5flower as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_upper_lower) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_516
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fupper_5flower.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_516
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_516
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_516
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_516
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_516 using

theorem case_517_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_517_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_517_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fupper_5fidem as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_upper_idem) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_517
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fupper_5fidem.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_517
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_517
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_517
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_517
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dupper_2didem s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_517 using

theorem case_518_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_518_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_518_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5flower_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_lower_len) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_518
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5flower_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_518
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_518
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_518
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_518
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_518 using

theorem case_519_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_519_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_519_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fupper_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_upper_len) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_519
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fupper_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_519
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_519
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_519
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_519
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_519 using

theorem case_520_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_520_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_520_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5flower_5ffrom_5fint as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_lower_from_int) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_520
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5flower_5ffrom_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_520
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_520
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_520
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_520
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_520 using

theorem case_521_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_521_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_521_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fupper_5ffrom_5fint as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_upper_from_int) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_521
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fupper_5ffrom_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_521
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_521
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_521
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_521
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_521 using

theorem case_522_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_522_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_522_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fto_5fint_5fconcat_5fneg_5fone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_to_int_concat_neg_one) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_522
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fto_5fint_5fconcat_5fneg_5fone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_522
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_522
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_522
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_522
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_522
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_522
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_522
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_522
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_522 using hn_v18 hn_v20

theorem case_523_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_523_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_523_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fis_5fdigit_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_is_digit_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_523
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fis_5fdigit_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_523
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_523
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_523
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_523
  store_step with ih.eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_523 using

theorem case_524_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_524_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_524_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fempty as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_empty) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_524
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fempty.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_524
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_524
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_524
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_524
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dempty s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_524 using

theorem case_525_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_525_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_525_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fempty_5feq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_empty_eq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_525
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fempty_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_525
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_525
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_525
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_525
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_525 using

theorem case_526_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_526_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_526_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fid as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_id) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_526
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fid.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_526
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_526
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_526
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_526
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2did s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_526 using

theorem case_527_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_527_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_527_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fconcat_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_concat_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_527
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fconcat_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_527
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_527
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_527
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 hinv2 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_527
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_527 using hn_v24 hn_v26

theorem case_528_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_528_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_528_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fconcat_5ftrue as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_concat_true) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_528
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fconcat_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_528
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_528
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_528
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 hinv2 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_528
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
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_528 using hn_v27 hn_v29 hn_v31

theorem case_529_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_529_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_529_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_concat_base_1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_529
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_529
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_529
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_529
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_529
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_529
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_529
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_529
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_529
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1 s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_529 using hn_v18 hn_v20

theorem case_530_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_530_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_530_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_leq_concat_base_2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_530
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_530
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_530
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_530
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_530
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_530
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_530
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_530
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_530
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2 s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_530 using hn_v18 hn_v20

theorem case_531_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_531_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_531_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5flt_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_lt_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_531
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flt_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_531
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_531
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_531
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_531
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_531
  store_step with ih.eo__24eo_5fprog_5fstr_2dlt_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_531 using

theorem case_532_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_532_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_532_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5ffrom_5fint_5fno_5fctn_5fnondigit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_from_int_no_ctn_nondigit) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_532
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5ffrom_5fint_5fno_5fctn_5fnondigit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_532
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_532
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_532
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_532
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_532
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v10 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_532
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v12 h_v13 dropping h_a3 h_v10 h_v6 h_v7 hinv2 s2 v10 v6 v7
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_532
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a0 h_v2 h_v5 h_v12 dropping h_v13 h_v14 h_v9 hinv3 s3 v13 v14 v9
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_v2 h_v5 h_v12 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v12 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v5 h_v16 dropping h_a0 h_v12 hinv5 s5 v12
  have hn_v17 := state_proven_nth_ne_stuck_of h_v17 (by good_tac)
  step as ⟨e_v18, he_v18⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v18 (by rw [he_v18]; rfl) h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 h_v16 dropping h_v17 he_v18 hinv6 e_v18 s6 v17
  store_step with ih.eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit s7 v2 v5 v16 v18 _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v16 h_v18 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying dropping h_v16 h_v18 h_v2 h_v5 hinv7 s7 v16 v18 v2 v5
  case_done hinv8 hG with h_v19 in EoCases.__eo_cmd_step_proven.case_532 using hn_v15 hn_v17

theorem case_533_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_533_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_533_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fctn_5fcontra as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_ctn_contra) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_533
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fctn_5fcontra.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_533
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_533
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_533
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_533
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_533
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_533
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_533
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_533
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_533 using hn_v18

theorem case_534_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_534_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_534_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_534
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_534
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_534
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_534
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_534
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_534
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_534
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dctn s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_534 using

theorem case_535_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_535_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_535_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5fdual_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_dual_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_535
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5fdual_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_535
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_535
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_535
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_535
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_535 using hn_v21 hn_v23

theorem case_536_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_536_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_536_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5fdual_5fctn_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_dual_ctn_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_536
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5fdual_5fctn_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_536
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_536
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_536
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_536
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_536 using hn_v21 hn_v23

theorem case_537_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_537_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_537_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5fself_5fctn_5fsimp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_self_ctn_simp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_537
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5fself_5fctn_5fsimp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_537
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_537
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_537
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_537
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_537
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_537 using

theorem case_538_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_538_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_538_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5femp_5fctn_5fsrc as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_emp_ctn_src) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_538
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5femp_5fctn_5fsrc.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_538
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_538
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_538
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_538
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_538
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_538
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_538
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_538 using hn_v15

theorem case_539_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_539_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_539_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_char_start_eq_len) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_539
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_539
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_539
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_539
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_539
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_539
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_539
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_539
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_539 using hn_v15

theorem case_540_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_540_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_540_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5frepl_5fchar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_contains_repl_char) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_540
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5frepl_5fchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_540
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_540
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_540
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_540
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_540 using hn_v21 hn_v23

theorem case_541_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_541_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_541_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fchar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_contains_repl_self_tgt_char) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_541
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_541
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_541
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_541
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_541
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_541
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_541
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_541
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_541 using hn_v15

theorem case_542_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_542_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_542_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fleq_5fone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_contains_repl_self_tgt_leq_one) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_542
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fleq_5fone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_542
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_542
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_542
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_542
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_542
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_542
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_542
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_542 using hn_v15

theorem case_543_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_543_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_543_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_contains_repl_self) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_543
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5frepl_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_543
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_543
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_543
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_543
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_543
  store_step with ih.eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_543 using

theorem case_544_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_544_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_544_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5frepl_5ftgt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_contains_repl_tgt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_544
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5frepl_5ftgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_544
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_544
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_544
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_544
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_544
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_544
  store_step with ih.eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_544 using

theorem case_545_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_545_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_545_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5flen_5fid as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_len_id) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_545
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5flen_5fid.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_545
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_545
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_545
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_545
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_545
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_545
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_545 using hn_v12

theorem case_546_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_546_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_546_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5ftgt_5fno_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_src_tgt_no_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_546
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5ftgt_5fno_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_546
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_546
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_546
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_546
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_546
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_546
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_546
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_546
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_546 using hn_v18

theorem case_547_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_547_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_547_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_tgt_self) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_547
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_547
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_547
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_547
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_547
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_547
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_547 using

theorem case_548_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_548_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_548_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fno_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_tgt_no_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_548
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fno_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_548
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_548
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_548
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_548
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_548
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_548
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_548
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_548
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_548 using hn_v18

theorem case_549_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_549_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_549_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_src_self) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_549
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_549
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_549
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_549
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_549
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_549
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_549
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_549 using

theorem case_550_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_550_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_550_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_src_inv_no_ctn1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_550
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_550
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_550
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_550
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_550
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_550
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_550
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_550
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_550 using hn_v15

theorem case_551_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_551_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_551_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_src_inv_no_ctn2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_551
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_551
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_551
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_551
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_551
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_551
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_551
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_551
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_551 using hn_v15

theorem case_552_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_552_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_552_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn3 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_src_inv_no_ctn3) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_552
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn3.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_552
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_552
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_552
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v23, s3, hinv3, h_v23⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v22 dropping h_a3 h_v15 h_v16 h_v19 hinv2 s2 v15 v16 v19
  pat_same v22 v23 with h_v22 h_v23 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_552
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v24, s4, hinv4, h_v24⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v18 h_v22 h_v23 hinv3 s3 v18 v22 v23
  have hn_v24 := state_proven_nth_ne_stuck_of h_v24 (by good_tac)
  step as ⟨e_v25, he_v25⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v25 (by rw [he_v25]; rfl) h_v24 hinv4 h64 as ⟨v25, s5, hinv5, h_v25⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v21 dropping h_v24 he_v25 hinv4 e_v25 s4 v24
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v21 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v26, s6, hinv6, h_v26⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_a0 h_v21 hinv5 s5 v21
  have hn_v26 := state_proven_nth_ne_stuck_of h_v26 (by good_tac)
  step as ⟨e_v27, he_v27⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v27 (by rw [he_v27]; rfl) h_v26 hinv6 h64 as ⟨v27, s7, hinv7, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 dropping h_v26 he_v27 hinv6 e_v27 s6 v26
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3 s7 v2 v5 v8 v11 v14 v25 v27 _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v25 h_v27 as ⟨v28, s8, hinv8, h_v28⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v25 h_v27 h_v5 h_v8 hinv7 s7 v11 v14 v2 v25 v27 v5 v8
  case_done hinv8 hG with h_v28 in EoCases.__eo_cmd_step_proven.case_552 using hn_v24 hn_v26

theorem case_553_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_553_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_553_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_dual_self) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_553
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_553
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_553
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_553
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_553
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_553
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_553 using

theorem case_554_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_554_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_554_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_dual_ite1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_554
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_554
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_554
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_554
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_554
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_554
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_554
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_554
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_554
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1 s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_554 using hn_v18

theorem case_555_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_555_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_555_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_dual_ite2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_555
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_555
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_555
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_555
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_555
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2 s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_555 using hn_v21 hn_v23

theorem case_556_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_556_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_556_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5frepl_5frepl_5flookahead_5fid_5fsimp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_repl_repl_lookahead_id_simp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_556
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5frepl_5frepl_5flookahead_5fid_5fsimp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_556
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_556
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_556
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_556
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_556
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_556
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_556
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_556
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_556 using hn_v18 hn_v20

theorem case_557_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_557_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_557_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fall_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_all_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_557
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fall_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_557
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_557
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a3 dropping h_a2 h_v1 hinv2 s2 v1
  pat_same a3 v2 with h_a3 h_v2 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_557
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_a3 h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_re_2eall.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v3 dropping hinv4 s4
  store_step with Store.apply_rep s5 v3 v4 _ _ hinv5 h64 h_v3 h_v4 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv5 s5 v3 v4
  store_step with CtorSpec.eo_re_2e_2a.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v5 dropping hinv6 s6
  store_step with CtorSpec.eo_re_2eallchar.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v5 h_v6 dropping hinv7 s7
  store_step with Store.apply_rep s8 v6 v7 _ _ hinv8 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v5 dropping h_v6 h_v7 hinv8 s8 v6 v7
  store_step with Store.apply_rep s9 v5 v8 _ _ hinv9 h64 h_v5 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v5 h_v8 hinv9 s9 v5 v8
  case_done hinv10 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_557 using

theorem case_558_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_558_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_558_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fopt_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_opt_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_558
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fopt_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_558
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_558
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_558
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_558
  store_step with ih.eo__24eo_5fprog_5fre_2dopt_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_558 using

theorem case_559_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_559_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_559_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fdiff_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_diff_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_559
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fdiff_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_559
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_559
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_559
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_559
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_559
  store_step with ih.eo__24eo_5fprog_5fre_2ddiff_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_559 using

theorem case_560_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_560_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_560_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fplus_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_plus_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_560
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fplus_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_560
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_560
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_560
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_560
  store_step with ih.eo__24eo_5fprog_5fre_2dplus_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_560 using

theorem case_561_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_561_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_561_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5frepeat_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_repeat_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_561
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5frepeat_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_561
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_561
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_561
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_561
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_561
  store_step with ih.eo__24eo_5fprog_5fre_2drepeat_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_561 using

theorem case_562_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_562_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_562_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fconcat_5fstar_5fswap as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_concat_star_swap) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_562
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fconcat_5fstar_5fswap.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_562
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_562
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_562
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_562
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_562
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_562
  store_step with ih.eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_562 using

theorem case_563_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_563_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_563_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fconcat_5fstar_5frepeat as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_concat_star_repeat) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_563
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fconcat_5fstar_5frepeat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_563
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_563
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_563
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_563
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_563
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_563
  store_step with ih.eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_563 using

theorem case_564_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_564_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_564_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_concat_star_nullable1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_564
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_564
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_564
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_564
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_564
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_564
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_564
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_564
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_564 using hn_v15

theorem case_565_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_565_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_565_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_concat_star_nullable2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_565
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_565
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_565
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_565
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_565
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_565
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_565
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_565
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2 s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_565 using hn_v15

theorem case_566_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_566_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_566_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fconcat_5fmerge as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_concat_merge) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_566
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fconcat_5fmerge.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_566
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_566
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_566
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_566
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_566
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_566
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_566
  store_step with ih.eo__24eo_5fprog_5fre_2dconcat_2dmerge s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_566 using

theorem case_567_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_567_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_567_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5funion_5fall as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_union_all) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_567
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5funion_5fall.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_567
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_567
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_567
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_567
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_567
  store_step with ih.eo__24eo_5fprog_5fre_2dunion_2dall s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_567 using

theorem case_568_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_568_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_568_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5funion_5fconst_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_union_const_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_568
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5funion_5fconst_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_568
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_568
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_568
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_568
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_568
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_568
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_568
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dunion_2dconst_2delim s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_568 using hn_v15

theorem case_569_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_569_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_569_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5finter_5fconst_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_inter_const_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_569
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5finter_5fconst_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_569
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_569
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_569
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_569
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_569
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_569
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_569
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dinter_2dconst_2delim s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_569 using hn_v15

theorem case_570_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_570_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_570_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5finter_5fall as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_inter_all) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_570
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5finter_5fall.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_570
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_570
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_570
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_570
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_570
  store_step with ih.eo__24eo_5fprog_5fre_2dinter_2dall s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_570 using

theorem case_571_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_571_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_571_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fstar_5fnone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_star_none) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_571
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fstar_5fnone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_571
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_571
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a3 dropping h_a2 h_v1 hinv2 s2 v1
  pat_same a3 v2 with h_a3 h_v2 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_571
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_a3 h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_re_2e_2a.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_re_2enone.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v3 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v3 dropping h_v4 h_v5 hinv6 s6 v4 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with CtorSpec.eo_str_2eto_5fre.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v7 dropping hinv8 s8
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s9 _ _ rfl hinv9 h64 as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_v7 h_v8 dropping hinv9 s9
  store_step with Store.apply_rep s10 v8 v9 _ _ hinv10 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v7 dropping h_v8 h_v9 hinv10 s10 v8 v9
  store_step with Store.apply_rep s11 v7 v10 _ _ hinv11 h64 h_v7 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying dropping h_v10 h_v7 hinv11 s11 v10 v7
  case_done hinv12 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_571 using

theorem case_572_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_572_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_572_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fstar_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_star_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_572
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fstar_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_572
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_572
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a3 dropping h_a2 h_v1 hinv2 s2 v1
  pat_same a3 v2 with h_a3 h_v2 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_572
  store_step with CtorSpec.eo__3d.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_a3 h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_re_2e_2a.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v3 dropping hinv4 s4
  store_step with CtorSpec.eo_str_2eto_5fre.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v3 h_v4 dropping hinv5 s5
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s6 _ _ rfl hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v3 h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v3 h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_v3 dropping h_v4 h_v7 hinv8 s8 v4 v7
  store_step with Store.apply_rep s9 v3 v8 _ _ hinv9 h64 h_v3 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying dropping h_v3 h_v8 hinv9 s9 v3 v8
  store_step with CtorSpec.eo_str_2eto_5fre.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_v9 dropping hinv10 s10
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s11 _ _ rfl hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_v9 h_v10 dropping hinv11 s11
  store_step with Store.apply_rep s12 v10 v11 _ _ hinv12 h64 h_v10 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_v9 dropping h_v10 h_v11 hinv12 s12 v10 v11
  store_step with Store.apply_rep s13 v9 v12 _ _ hinv13 h64 h_v9 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying dropping h_v12 h_v9 hinv13 s13 v12 v9
  case_done hinv14 hG with h_v13 in EoCases.__eo_cmd_step_proven.case_572 using

theorem case_573_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_573_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_573_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fstar_5fstar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_star_star) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_573
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fstar_5fstar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_573
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_573
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_573
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_573
  store_step with ih.eo__24eo_5fprog_5fre_2dstar_2dstar s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_573 using

theorem case_574_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_574_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_574_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5frange_5frefl as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_range_refl) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_574
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5frange_5frefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_574
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_574
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_574
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_574
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_574
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fre_2drange_2drefl s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_574 using hn_v9

theorem case_575_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_575_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_575_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5frange_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_range_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_575
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5frange_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_575
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_575
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_575
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_575
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_575
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v10 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_575
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_575
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v6 h_v7 hinv2 s2 v10 v13 v6 v7
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_575
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v12 h_v15 dropping h_v16 h_v17 h_v9 hinv3 s3 v16 v17 v9
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v12 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v12 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v19 dropping h_v12 hinv5 s5 v12
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v15 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v15 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v2 h_v5 h_v19 h_v21 dropping h_a0 h_v15 hinv7 s7 v15
  have hn_v22 := state_proven_nth_ne_stuck_of h_v22 (by good_tac)
  step as ⟨e_v23, he_v23⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v23 (by rw [he_v23]; rfl) h_v22 hinv8 h64 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v2 h_v5 h_v19 h_v21 dropping h_v22 he_v23 hinv8 e_v23 s8 v22
  store_step with ih.eo__24eo_5fprog_5fre_2drange_2demp s9 v2 v5 v19 v21 v23 _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v19 h_v21 h_v23 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v23 h_v5 hinv9 s9 v19 v2 v21 v23 v5
  case_done hinv10 hG with h_v24 in EoCases.__eo_cmd_step_proven.case_575 using hn_v18 hn_v20 hn_v22

theorem case_576_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_576_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_576_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5frange_5fnon_5fsingleton_5f1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_range_non_singleton_1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_576
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5frange_5fnon_5fsingleton_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_576
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_576
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_576
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_576
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_576
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_576
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fre_2drange_2dnon_2dsingleton_2d1 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_576 using hn_v12

theorem case_577_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_577_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_577_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5frange_5fnon_5fsingleton_5f2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_range_non_singleton_2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_577
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5frange_5fnon_5fsingleton_5f2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_577
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_577
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_577
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_577
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_577
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_577
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fre_2drange_2dnon_2dsingleton_2d2 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_577 using hn_v12

theorem case_578_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_578_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_578_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fstar_5funion_5fchar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_star_union_char) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_578
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fstar_5funion_5fchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_578
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_578
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_578
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_578
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_578
  store_step with ih.eo__24eo_5fprog_5fre_2dstar_2dunion_2dchar s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_578 using

theorem case_579_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_579_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_579_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fstar_5funion_5fdrop_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_star_union_drop_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_579
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fstar_5funion_5fdrop_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_579
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_579
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_579
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_579
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_579
  store_step with ih.eo__24eo_5fprog_5fre_2dstar_2dunion_2ddrop_2demp s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_579 using

theorem case_580_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_580_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_580_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5floop_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_loop_neg) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_580
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5floop_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_580
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_580
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_580
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_580
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_580
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_580
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_580
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dloop_2dneg s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_580 using hn_v15

theorem case_581_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_581_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_581_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5floop_5fstar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_loop_star) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_581
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5floop_5fstar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_581
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_581
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_581
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_581
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_581
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_581
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_581
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_581
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fre_2dloop_2dstar s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_581 using hn_v18 hn_v20

theorem case_582_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_582_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_582_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5finter_5fcstring as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_inter_cstring) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_582
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5finter_5fcstring.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_582
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_582
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_582
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_582
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_582
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_582
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_582
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dinter_2dcstring s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_582 using hn_v15

theorem case_583_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_583_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_583_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5finter_5fcstring_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_inter_cstring_neg) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_583
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5finter_5fcstring_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_583
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_583
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_583
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_583
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_583
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_583
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_583
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fre_2dinter_2dcstring_2dneg s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_583 using hn_v15

theorem case_584_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_584_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_584_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5finter_5fconst_5fconst_5fconflict as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_inter_const_const_conflict) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_584
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5finter_5fconst_5fconst_5fconflict.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_584
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_584
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_584
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_584
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fre_2dinter_2dconst_2dconst_2dconflict s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_584 using hn_v21

theorem case_585_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_585_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_585_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5flen_5finclude as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_len_include) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_585
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5flen_5finclude.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_585
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_585
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_585
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_585
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_585
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_585
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_585
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_585
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_585 using hn_v18

theorem case_586_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_586_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_586_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5flen_5finclude_5fpre as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_len_include_pre) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_586
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5flen_5finclude_5fpre.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_586
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_586
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_586
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_586
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_586
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_586
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_586
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_586
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dinclude_2dpre s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_586 using hn_v18

theorem case_587_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_587_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_587_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5flen_5fnorm as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_substr_len_norm) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_587
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5flen_5fnorm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_587
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_587
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_587
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_587
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_587
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_587
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_587
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2dsubstr_2dlen_2dnorm s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_587 using hn_v15

theorem case_588_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_588_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_588_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5flen_5frev as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_len_rev) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_588
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5flen_5frev.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_588
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_588
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_588
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_588
  store_step with ih.eo__24eo_5fprog_5fseq_2dlen_2drev s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_588 using

theorem case_589_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_589_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_589_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5frev_5frev as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_rev_rev) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_589
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5frev_5frev.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_589
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_589
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_589
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_589
  store_step with ih.eo__24eo_5fprog_5fseq_2drev_2drev s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_589 using

theorem case_590_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_590_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_590_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5frev_5fconcat as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_rev_concat) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_590
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5frev_5fconcat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_590
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_590
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_590
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_590
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_590
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_590
  store_step with ih.eo__24eo_5fprog_5fseq_2drev_2dconcat s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_590 using

theorem case_591_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_591_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_591_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5fself_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_self_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_591
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5fself_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_591
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_591
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_591
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_591
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_591
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_591
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_591
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2demp s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_591 using hn_v15

theorem case_592_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_592_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_592_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5fno_5fchange as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_no_change) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_592
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5fno_5fchange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_592
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_592
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_592
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_592
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_592
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_592
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_592
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dno_2dchange s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_592 using hn_v15

theorem case_593_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_593_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_593_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5ftgt_5feq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_tgt_eq_len) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_593
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5ftgt_5feq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_593
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_593
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_593
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_593
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_593
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_593
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_593
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dtgt_2deq_2dlen s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_593 using hn_v15

theorem case_594_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_594_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_594_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5flen_5fone_5femp_5fprefix as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_len_one_emp_prefix) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_594
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5flen_5fone_5femp_5fprefix.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_594
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_594
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_594
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_594
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_594
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_594
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_594
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_594
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dlen_2done_2demp_2dprefix s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_594 using hn_v18 hn_v20

theorem case_595_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_595_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_595_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5femp_5ftgt_5fnemp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_emp_tgt_nemp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_595
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5femp_5ftgt_5fnemp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_595
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_595
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_595
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_595
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2demp_2dtgt_2dnemp s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_595 using hn_v21 hn_v23

theorem case_596_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_596_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_596_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5fnemp_5fsrc_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_nemp_src_emp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_596
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5fnemp_5fsrc_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_596
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_596
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v16 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_596
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v18 h_v19 dropping h_a3 h_v12 h_v13 h_v16 hinv2 s2 v12 v13 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_596
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v15 h_v19 h_v20 hinv3 s3 v15 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v18 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v18 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_a0 h_v18 hinv5 s5 v18
  have hn_v23 := state_proven_nth_ne_stuck_of h_v23 (by good_tac)
  step as ⟨e_v24, he_v24⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v24 (by rw [he_v24]; rfl) h_v23 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v22 dropping h_v23 he_v24 hinv6 e_v24 s6 v23
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dnemp_2dsrc_2demp s7 v2 v5 v8 v11 v22 v24 _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v22 h_v24 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying dropping h_v11 h_v2 h_v22 h_v24 h_v5 h_v8 hinv7 s7 v11 v2 v22 v24 v5 v8
  case_done hinv8 hG with h_v25 in EoCases.__eo_cmd_step_proven.case_596 using hn_v21 hn_v23

theorem case_597_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_597_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_597_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5feq_5frepl_5fself_5fsrc as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_eq_repl_self_src) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_597
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5feq_5frepl_5fself_5fsrc.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_597
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_597
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_597
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_597
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_597
  store_step with ih.eo__24eo_5fprog_5fstr_2deq_2drepl_2dself_2dsrc s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_597 using

theorem case_598_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_598_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_598_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5flen_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_len_unit) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_598
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5flen_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_598
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_598
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_598
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_598
  store_step with ih.eo__24eo_5fprog_5fseq_2dlen_2dunit s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_598 using

theorem case_599_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_599_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_599_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5fnth_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_nth_unit) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_599
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5fnth_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_599
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_599
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_599
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_599
  store_step with ih.eo__24eo_5fprog_5fseq_2dnth_2dunit s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_599 using

theorem case_600_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_600_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_600_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5fnth_5fconcat_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_nth_concat_unit) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_600
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5fnth_5fconcat_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_600
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_600
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_600
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_600
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_600
  store_step with ih.eo__24eo_5fprog_5fseq_2dnth_2dconcat_2dunit s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_600 using

theorem case_601_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_601_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_601_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5fnth_5fconcat_5funit_5fgen as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_nth_concat_unit_gen) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_601
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5fnth_5fconcat_5funit_5fgen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_601
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_601
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_601
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_601
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fseq_2dnth_2dconcat_2dunit_2dgen s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_601 using hn_v21

theorem case_602_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_602_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_602_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5frev_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_rev_unit) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_602
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5frev_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_602
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_602
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_602
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_602
  store_step with ih.eo__24eo_5fprog_5fseq_2drev_2dunit s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_602 using

theorem case_603_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_603_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_603_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fin_5fempty as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_in_empty) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_603
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fin_5fempty.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_603
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_603
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_603
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_603
  store_step with ih.eo__24eo_5fprog_5fre_2din_2dempty s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_603 using

theorem case_604_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_604_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_604_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fin_5fsigma as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_in_sigma) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_604
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fin_5fsigma.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_604
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_604
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_604
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_604
  store_step with ih.eo__24eo_5fprog_5fre_2din_2dsigma s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_604 using

end pathos_compiled_checker
