module
public import $PROOFS$.Head
public import $PROOFS$.Part5
public import $PROOFS$.Part6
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

theorem case_605_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_605_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_605_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fin_5fsigma_5fstar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_in_sigma_star) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_605
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fin_5fsigma_5fstar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_605
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_605
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_605
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_605
  store_step with ih.eo__24eo_5fprog_5fre_2din_2dsigma_2dstar s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_605 using

theorem case_606_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_606_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_606_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fin_5fcstring as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_in_cstring) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_606
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fin_5fcstring.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_606
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_606
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_606
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_606
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_606
  store_step with ih.eo__24eo_5fprog_5fre_2din_2dcstring s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_606 using

theorem case_607_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_607_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_607_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fin_5fcomp as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_in_comp) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_607
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fin_5fcomp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_607
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_607
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_607
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_607
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_607
  store_step with ih.eo__24eo_5fprog_5fre_2din_2dcomp s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_607 using

theorem case_608_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_608_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_608_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5funion_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_union_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_608
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5funion_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_608
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_608
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_608
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_608
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_608
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_608
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_608
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2dunion_2delim s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_608 using

theorem case_609_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_609_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_609_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5finter_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_inter_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_609
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5finter_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_609
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_609
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_609
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_609
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_609
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_609
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_609
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2dinter_2delim s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_609 using

theorem case_610_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_610_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_610_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5frange_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_range_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_610
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5frange_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_610
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_610
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_610
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_610
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_610
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_610
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_610
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_610
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2drange_2delim s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_610 using hn_v18 hn_v20

theorem case_611_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_611_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_611_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5fcontains as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_contains) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_611
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5fcontains.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_611
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_611
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_611
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_611
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_611
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2dcontains s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_611 using

theorem case_612_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_612_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_612_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5ffrom_5fint_5fnemp_5fdig_5frange as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_from_int_nemp_dig_range) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_612
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5ffrom_5fint_5fnemp_5fdig_5frange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_612
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_612
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_612
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_612
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_612
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2dnemp_2ddig_2drange s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_612 using hn_v9

theorem case_613_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_613_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_613_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fin_5fre_5ffrom_5fint_5fdig_5frange as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_in_re_from_int_dig_range) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_613
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fin_5fre_5ffrom_5fint_5fdig_5frange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_613
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_613
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_613
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_613
  store_step with ih.eo__24eo_5fprog_5fstr_2din_2dre_2dfrom_2dint_2ddig_2drange s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_613 using

theorem case_614_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_614_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_614_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ere_5fchar_5fin_5fstr_5fstar as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.re_char_in_str_star) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_614
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ere_5fchar_5fin_5fstr_5fstar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_614
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_614
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_614
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_614
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_614
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_614
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fre_2dchar_2din_2dstr_2dstar s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_614 using hn_v12

theorem case_615_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_615_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_615 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_615 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_615_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eeq_5frefl as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.eq_refl) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_615
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eeq_5frefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_615
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_615
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_615
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_615
  store_step with ih.eo__24eo_5fprog_5feq_2drefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_615 using

theorem case_616_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_616_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_616 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_616 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_616_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eeq_5fsymm as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.eq_symm) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_616
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eeq_5fsymm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_616
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_616
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_616
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_616
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_616
  store_step with ih.eo__24eo_5fprog_5feq_2dsymm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_616 using

theorem case_617_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_617_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_617 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_617 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_617_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eeq_5fcond_5fdeq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.eq_cond_deq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_617
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eeq_5fcond_5fdeq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_617
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_617
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_617
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_617
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_617
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_617
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_617
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5feq_2dcond_2ddeq s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_617 using hn_v15

theorem case_618_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_618_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_618 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_618 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_618_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eeq_5fite_5flift as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.eq_ite_lift) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_618
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eeq_5fite_5flift.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_618
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_618
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_618
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_618
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_618
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_618
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_618
  store_step with ih.eo__24eo_5fprog_5feq_2dite_2dlift s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_618 using

theorem case_619_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_619_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_619 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_619 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_619_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edistinct_5fbinary_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.distinct_binary_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_619
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edistinct_5fbinary_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_619
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_619
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_619
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_619
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_619
  store_step with ih.eo__24eo_5fprog_5fdistinct_2dbinary_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_619 using

theorem case_620_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_620_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_620 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_620 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_620_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_bv2nat_int2bv) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_620
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_620
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_620
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_620
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_620
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_620
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_620
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fuf_2dbv2nat_2dint2bv s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_620 using hn_v12

theorem case_621_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_621_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_621 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_621 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_621_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv_5fextend as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_bv2nat_int2bv_extend) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_621
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv_5fextend.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_621
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_621
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_621
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_621
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_621
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_621
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_621
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_621
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fuf_2dbv2nat_2dint2bv_2dextend s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_621 using hn_v18 hn_v20

theorem case_622_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_622_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_622 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_622 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_622_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv_5fextract as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_bv2nat_int2bv_extract) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_622
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fbv2nat_5fint2bv_5fextract.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_622
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_622
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_622
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_622
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_622
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_622
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_622
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_622
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fuf_2dbv2nat_2dint2bv_2dextract s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_622 using hn_v18 hn_v20

theorem case_623_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_623_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_623 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_623 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_623_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fint2bv_5fbv2nat as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_int2bv_bv2nat) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_623
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fint2bv_5fbv2nat.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_623
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_623
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_623
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_623
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_623
  store_step with ih.eo__24eo_5fprog_5fuf_2dint2bv_2dbv2nat s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_623 using

theorem case_624_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_624_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_624 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_624 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_624_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fbv2nat_5fgeq_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_bv2nat_geq_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_624
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fbv2nat_5fgeq_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_624
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_624
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_624
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_624
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_624
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_624
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_624
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fuf_2dbv2nat_2dgeq_2delim s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_624 using hn_v15

theorem case_625_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_625_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_625 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_625 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_625_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fint2bv_5fbvult_5fequiv as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_int2bv_bvult_equiv) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_625
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fint2bv_5fbvult_5fequiv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_625
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_625
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_625
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_625
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_625
  store_step with ih.eo__24eo_5fprog_5fuf_2dint2bv_2dbvult_2dequiv s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_625 using

theorem case_626_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_626_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_626 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_626 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_626_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fint2bv_5fbvule_5fequiv as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_int2bv_bvule_equiv) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_626
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fint2bv_5fbvule_5fequiv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_626
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_626
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_626
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_626
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_626
  store_step with ih.eo__24eo_5fprog_5fuf_2dint2bv_2dbvule_2dequiv s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_626 using

theorem case_627_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_627_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_627 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_627 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_627_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2euf_5fsbv_5fto_5fint_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.uf_sbv_to_int_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_627
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2euf_5fsbv_5fto_5fint_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_627
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_627
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_627
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_627
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_627
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_627
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_627
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_627
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5fuf_2dsbv_2dto_2dint_2delim s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_627 using hn_v18 hn_v20

theorem case_628_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_628_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_628 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_628 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_628_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eevaluate as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.evaluate) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_628
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eevaluate.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_628
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_628
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_628
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_628
  store_step with ih.eo__24eo_5fprog_5fevaluate s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_628 using

theorem case_629_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_629_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_629 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_629 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_629_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edistinct_5fvalues as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.distinct_values) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_629
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edistinct_5fvalues.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_629
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_629
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_629
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_629
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_629
  store_step with ih.eo__24eo_5fprog_5fdistinct_5fvalues s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_629 using

theorem case_630_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_630_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_630 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_630 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_630_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eaci_5fnorm as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.aci_norm) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_630
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eaci_5fnorm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_630
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_630
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_630
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_630
  store_step with ih.eo__24eo_5fprog_5faci_5fnorm s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_630 using

theorem case_631_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_631_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_631 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_631 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_631_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eabsorb as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.absorb) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_631
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eabsorb.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_631
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_631
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_631
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_631
  store_step with ih.eo__24eo_5fprog_5fabsorb s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_631 using

theorem case_632_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_632_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_632 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_632 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_632_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edistinct_5fcard_5fconflict as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.distinct_card_conflict) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_632
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edistinct_5fcard_5fconflict.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_632
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_632
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_632
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_632
  store_step with ih.eo__24eo_5fprog_5fdistinct_2dcard_2dconflict s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_632 using

theorem case_633_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_633_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_633 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_633 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_633_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.construct_stuck_spec s e_v0 (by rw [he_v0]; exact empty_args) hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping he_v0 e_v0
  case_done hinv1 hG with h_v0 in EoCases.__eo_cmd_step_proven.case_633 using

theorem cases_0_0_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_0_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_0⟩ using
  group_step with case_1_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_1⟩ using hl_0
  group_step with case_2_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_2⟩ using hl_0 hl_1
  group_step with case_3_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_3⟩ using hl_0 hl_1 hl_2
  group_step with case_4_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_4⟩ using hl_0 hl_1 hl_2 hl_3
  group_step with case_5_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_5⟩ using hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with case_6_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_6⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with case_7_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_1_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_8⟩ using
  group_step with case_9_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_9⟩ using hl_8
  group_step with case_10_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_10⟩ using hl_8 hl_9
  group_step with case_11_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_11⟩ using hl_8 hl_9 hl_10
  group_step with case_12_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_12⟩ using hl_8 hl_9 hl_10 hl_11
  group_step with case_13_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_13⟩ using hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with case_14_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_14⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with case_15_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_2_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_2_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_16_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_16⟩ using
  group_step with case_17_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_17⟩ using hl_16
  group_step with case_18_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_18⟩ using hl_16 hl_17
  group_step with case_19_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_19⟩ using hl_16 hl_17 hl_18
  group_step with case_20_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_20⟩ using hl_16 hl_17 hl_18 hl_19
  group_step with case_21_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_21⟩ using hl_16 hl_17 hl_18 hl_19 hl_20
  group_step with case_22_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_22⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21
  group_step with case_23_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22
  group_none hinv8 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩

theorem cases_0_3_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_3_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_24_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_24⟩ using
  group_step with case_25_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_25⟩ using hl_24
  group_step with case_26_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_26⟩ using hl_24 hl_25
  group_step with case_27_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_27⟩ using hl_24 hl_25 hl_26
  group_step with case_28_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_28⟩ using hl_24 hl_25 hl_26 hl_27
  group_step with case_29_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_29⟩ using hl_24 hl_25 hl_26 hl_27 hl_28
  group_step with case_30_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_30⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29
  group_step with case_31_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_31⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30
  group_none hinv8 hG with ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

theorem cases_0_4_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_4_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_32_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_32⟩ using
  group_step with case_33_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_33⟩ using hl_32
  group_step with case_34_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_34⟩ using hl_32 hl_33
  group_step with case_35_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_35⟩ using hl_32 hl_33 hl_34
  group_step with case_36_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_36⟩ using hl_32 hl_33 hl_34 hl_35
  group_step with case_37_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_37⟩ using hl_32 hl_33 hl_34 hl_35 hl_36
  group_step with case_38_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_38⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37
  group_step with case_39_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_39⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38
  group_none hinv8 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩

theorem cases_0_5_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_5_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_40_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_40⟩ using
  group_step with case_41_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_41⟩ using hl_40
  group_step with case_42_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_42⟩ using hl_40 hl_41
  group_step with case_43_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_43⟩ using hl_40 hl_41 hl_42
  group_step with case_44_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_44⟩ using hl_40 hl_41 hl_42 hl_43
  group_step with case_45_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_45⟩ using hl_40 hl_41 hl_42 hl_43 hl_44
  group_step with case_46_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_46⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45
  group_step with case_47_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_47⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46
  group_none hinv8 hG with ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

theorem cases_0_6_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_6_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_48_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_48⟩ using
  group_step with case_49_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_49⟩ using hl_48
  group_step with case_50_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_50⟩ using hl_48 hl_49
  group_step with case_51_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_51⟩ using hl_48 hl_49 hl_50
  group_step with case_52_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_52⟩ using hl_48 hl_49 hl_50 hl_51
  group_step with case_53_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_53⟩ using hl_48 hl_49 hl_50 hl_51 hl_52
  group_step with case_54_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_54⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53
  group_step with case_55_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_55⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54
  group_none hinv8 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩

theorem cases_0_7_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_7_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_7_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_56_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_56⟩ using
  group_step with case_57_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_57⟩ using hl_56
  group_step with case_58_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_58⟩ using hl_56 hl_57
  group_step with case_59_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_59⟩ using hl_56 hl_57 hl_58
  group_step with case_60_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_60⟩ using hl_56 hl_57 hl_58 hl_59
  group_step with case_61_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_61⟩ using hl_56 hl_57 hl_58 hl_59 hl_60
  group_step with case_62_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_62⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61
  group_step with case_63_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_63⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62
  group_none hinv8 hG with ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_0_8_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_8_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_8_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_64_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_64⟩ using
  group_step with case_65_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_65⟩ using hl_64
  group_step with case_66_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_66⟩ using hl_64 hl_65
  group_step with case_67_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_67⟩ using hl_64 hl_65 hl_66
  group_step with case_68_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_68⟩ using hl_64 hl_65 hl_66 hl_67
  group_step with case_69_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_69⟩ using hl_64 hl_65 hl_66 hl_67 hl_68
  group_step with case_70_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_70⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69
  group_step with case_71_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_71⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70
  group_none hinv8 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71⟩

theorem cases_0_9_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_9_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_9_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_72_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_72⟩ using
  group_step with case_73_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_73⟩ using hl_72
  group_step with case_74_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_74⟩ using hl_72 hl_73
  group_step with case_75_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_75⟩ using hl_72 hl_73 hl_74
  group_step with case_76_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_76⟩ using hl_72 hl_73 hl_74 hl_75
  group_step with case_77_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_77⟩ using hl_72 hl_73 hl_74 hl_75 hl_76
  group_step with case_78_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_78⟩ using hl_72 hl_73 hl_74 hl_75 hl_76 hl_77
  group_step with case_79_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_79⟩ using hl_72 hl_73 hl_74 hl_75 hl_76 hl_77 hl_78
  group_none hinv8 hG with ⟨hl_72, hl_73, hl_74, hl_75, hl_76, hl_77, hl_78, hl_79⟩

theorem cases_0_10_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_10_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_10_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_80_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_80⟩ using
  group_step with case_81_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_81⟩ using hl_80
  group_step with case_82_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_82⟩ using hl_80 hl_81
  group_step with case_83_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_83⟩ using hl_80 hl_81 hl_82
  group_step with case_84_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_84⟩ using hl_80 hl_81 hl_82 hl_83
  group_step with case_85_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_85⟩ using hl_80 hl_81 hl_82 hl_83 hl_84
  group_step with case_86_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_86⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85
  group_step with case_87_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_87⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85 hl_86
  group_none hinv8 hG with ⟨hl_80, hl_81, hl_82, hl_83, hl_84, hl_85, hl_86, hl_87⟩

theorem cases_0_11_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_11_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_11_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_88_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_88⟩ using
  group_step with case_89_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_89⟩ using hl_88
  group_step with case_90_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_90⟩ using hl_88 hl_89
  group_step with case_91_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_91⟩ using hl_88 hl_89 hl_90
  group_step with case_92_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_92⟩ using hl_88 hl_89 hl_90 hl_91
  group_step with case_93_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_93⟩ using hl_88 hl_89 hl_90 hl_91 hl_92
  group_step with case_94_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_94⟩ using hl_88 hl_89 hl_90 hl_91 hl_92 hl_93
  group_step with case_95_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_95⟩ using hl_88 hl_89 hl_90 hl_91 hl_92 hl_93 hl_94
  group_none hinv8 hG with ⟨hl_88, hl_89, hl_90, hl_91, hl_92, hl_93, hl_94, hl_95⟩

theorem cases_0_12_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_12_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_12_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_96_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_96⟩ using
  group_step with case_97_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_97⟩ using hl_96
  group_step with case_98_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_98⟩ using hl_96 hl_97
  group_step with case_99_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_99⟩ using hl_96 hl_97 hl_98
  group_step with case_100_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_100⟩ using hl_96 hl_97 hl_98 hl_99
  group_step with case_101_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_101⟩ using hl_96 hl_97 hl_98 hl_99 hl_100
  group_step with case_102_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_102⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101
  group_step with case_103_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_103⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101 hl_102
  group_none hinv8 hG with ⟨hl_96, hl_97, hl_98, hl_99, hl_100, hl_101, hl_102, hl_103⟩

theorem cases_0_13_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_13_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_13_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_104_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_104⟩ using
  group_step with case_105_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_105⟩ using hl_104
  group_step with case_106_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_106⟩ using hl_104 hl_105
  group_step with case_107_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_107⟩ using hl_104 hl_105 hl_106
  group_step with case_108_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_108⟩ using hl_104 hl_105 hl_106 hl_107
  group_step with case_109_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_109⟩ using hl_104 hl_105 hl_106 hl_107 hl_108
  group_step with case_110_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_110⟩ using hl_104 hl_105 hl_106 hl_107 hl_108 hl_109
  group_step with case_111_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_111⟩ using hl_104 hl_105 hl_106 hl_107 hl_108 hl_109 hl_110
  group_none hinv8 hG with ⟨hl_104, hl_105, hl_106, hl_107, hl_108, hl_109, hl_110, hl_111⟩

theorem cases_0_14_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_14_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_14_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_112_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_112⟩ using
  group_step with case_113_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_113⟩ using hl_112
  group_step with case_114_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_114⟩ using hl_112 hl_113
  group_step with case_115_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_115⟩ using hl_112 hl_113 hl_114
  group_step with case_116_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_116⟩ using hl_112 hl_113 hl_114 hl_115
  group_step with case_117_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_117⟩ using hl_112 hl_113 hl_114 hl_115 hl_116
  group_step with case_118_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_118⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117
  group_step with case_119_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_119⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117 hl_118
  group_none hinv8 hG with ⟨hl_112, hl_113, hl_114, hl_115, hl_116, hl_117, hl_118, hl_119⟩

theorem cases_0_15_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_15_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_15_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_120_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_120⟩ using
  group_step with case_121_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_121⟩ using hl_120
  group_step with case_122_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_122⟩ using hl_120 hl_121
  group_step with case_123_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_123⟩ using hl_120 hl_121 hl_122
  group_step with case_124_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_124⟩ using hl_120 hl_121 hl_122 hl_123
  group_step with case_125_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_125⟩ using hl_120 hl_121 hl_122 hl_123 hl_124
  group_step with case_126_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_126⟩ using hl_120 hl_121 hl_122 hl_123 hl_124 hl_125
  group_step with case_127_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_127⟩ using hl_120 hl_121 hl_122 hl_123 hl_124 hl_125 hl_126
  group_none hinv8 hG with ⟨hl_120, hl_121, hl_122, hl_123, hl_124, hl_125, hl_126, hl_127⟩

theorem cases_0_16_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_16_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_16_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_128_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_128⟩ using
  group_step with case_129_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_129⟩ using hl_128
  group_step with case_130_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_130⟩ using hl_128 hl_129
  group_step with case_131_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_131⟩ using hl_128 hl_129 hl_130
  group_step with case_132_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_132⟩ using hl_128 hl_129 hl_130 hl_131
  group_step with case_133_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_133⟩ using hl_128 hl_129 hl_130 hl_131 hl_132
  group_step with case_134_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_134⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133
  group_step with case_135_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_135⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133 hl_134
  group_none hinv8 hG with ⟨hl_128, hl_129, hl_130, hl_131, hl_132, hl_133, hl_134, hl_135⟩

theorem cases_0_17_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_17_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_17_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_136_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_136⟩ using
  group_step with case_137_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_137⟩ using hl_136
  group_step with case_138_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_138⟩ using hl_136 hl_137
  group_step with case_139_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_139⟩ using hl_136 hl_137 hl_138
  group_step with case_140_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_140⟩ using hl_136 hl_137 hl_138 hl_139
  group_step with case_141_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_141⟩ using hl_136 hl_137 hl_138 hl_139 hl_140
  group_step with case_142_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_142⟩ using hl_136 hl_137 hl_138 hl_139 hl_140 hl_141
  group_step with case_143_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_143⟩ using hl_136 hl_137 hl_138 hl_139 hl_140 hl_141 hl_142
  group_none hinv8 hG with ⟨hl_136, hl_137, hl_138, hl_139, hl_140, hl_141, hl_142, hl_143⟩

theorem cases_0_18_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_18_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_18_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_144_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_144⟩ using
  group_step with case_145_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_145⟩ using hl_144
  group_step with case_146_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_146⟩ using hl_144 hl_145
  group_step with case_147_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_147⟩ using hl_144 hl_145 hl_146
  group_step with case_148_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_148⟩ using hl_144 hl_145 hl_146 hl_147
  group_step with case_149_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_149⟩ using hl_144 hl_145 hl_146 hl_147 hl_148
  group_step with case_150_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_150⟩ using hl_144 hl_145 hl_146 hl_147 hl_148 hl_149
  group_step with case_151_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_151⟩ using hl_144 hl_145 hl_146 hl_147 hl_148 hl_149 hl_150
  group_none hinv8 hG with ⟨hl_144, hl_145, hl_146, hl_147, hl_148, hl_149, hl_150, hl_151⟩

theorem cases_0_19_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_19_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_19_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_152_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_152⟩ using
  group_step with case_153_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_153⟩ using hl_152
  group_step with case_154_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_154⟩ using hl_152 hl_153
  group_step with case_155_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_155⟩ using hl_152 hl_153 hl_154
  group_step with case_156_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_156⟩ using hl_152 hl_153 hl_154 hl_155
  group_step with case_157_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_157⟩ using hl_152 hl_153 hl_154 hl_155 hl_156
  group_step with case_158_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_158⟩ using hl_152 hl_153 hl_154 hl_155 hl_156 hl_157
  group_step with case_159_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_159⟩ using hl_152 hl_153 hl_154 hl_155 hl_156 hl_157 hl_158
  group_none hinv8 hG with ⟨hl_152, hl_153, hl_154, hl_155, hl_156, hl_157, hl_158, hl_159⟩

theorem cases_0_20_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_20_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_20_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_160_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_160⟩ using
  group_step with case_161_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_161⟩ using hl_160
  group_step with case_162_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_162⟩ using hl_160 hl_161
  group_step with case_163_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_163⟩ using hl_160 hl_161 hl_162
  group_step with case_164_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_164⟩ using hl_160 hl_161 hl_162 hl_163
  group_step with case_165_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_165⟩ using hl_160 hl_161 hl_162 hl_163 hl_164
  group_step with case_166_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_166⟩ using hl_160 hl_161 hl_162 hl_163 hl_164 hl_165
  group_step with case_167_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_167⟩ using hl_160 hl_161 hl_162 hl_163 hl_164 hl_165 hl_166
  group_none hinv8 hG with ⟨hl_160, hl_161, hl_162, hl_163, hl_164, hl_165, hl_166, hl_167⟩

theorem cases_0_21_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_21_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_21_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_168_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_168⟩ using
  group_step with case_169_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_169⟩ using hl_168
  group_step with case_170_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_170⟩ using hl_168 hl_169
  group_step with case_171_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_171⟩ using hl_168 hl_169 hl_170
  group_step with case_172_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s4 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_172⟩ using hl_168 hl_169 hl_170 hl_171
  group_step with case_173_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s5 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_173⟩ using hl_168 hl_169 hl_170 hl_171 hl_172
  group_step with case_174_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s6 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_174⟩ using hl_168 hl_169 hl_170 hl_171 hl_172 hl_173
  group_step with case_175_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s7 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv7 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_175⟩ using hl_168 hl_169 hl_170 hl_171 hl_172 hl_173 hl_174
  group_none hinv8 hG with ⟨hl_168, hl_169, hl_170, hl_171, hl_172, hl_173, hl_174, hl_175⟩

end pathos_compiled_checker
