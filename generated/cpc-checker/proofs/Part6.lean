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

theorem case_121_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_121_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_121_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5foverlap_5fsplit_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_overlap_split_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_121
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5foverlap_5fsplit_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_121
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_121
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_121
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_121
  store_step with ih.eo__24eo_5fprog_5fstr_2doverlap_2dsplit_2dctn s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_121 using

theorem case_122_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_122_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_122_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5fctn as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_overlap_endpoints_ctn) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_122
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5fctn.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_122
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_122
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_122
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_122
  store_step with ih.eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dctn s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_122 using

theorem case_123_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_123_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_123_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5findexof as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_overlap_endpoints_indexof) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_123
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5findexof.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_123
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_123
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_123
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_123
  store_step with ih.eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dindexof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_123 using

theorem case_124_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_124_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_124_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5freplace as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_overlap_endpoints_replace) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_124
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5foverlap_5fendpoints_5freplace.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_124
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_124
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_124
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_124
  store_step with ih.eo__24eo_5fprog_5fstr_2doverlap_2dendpoints_2dreplace s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_124 using

theorem case_125_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_125_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_125_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fre_5feval as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_indexof_re_eval) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_125
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fre_5feval.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_125
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_125
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_125
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_125
  store_step with ih.eo__24eo_5fprog_5fstr_2dindexof_2dre_2deval s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_125 using

theorem case_126_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_126_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_126_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5fre_5feval as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_re_eval) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_126
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5fre_5feval.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_126
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_126
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_126
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_126
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2dre_2deval s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_126 using

theorem case_127_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_127_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_127_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5freplace_5fre_5fall_5feval as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.str_replace_re_all_eval) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_127
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5freplace_5fre_5fall_5feval.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_127
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_127
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_127
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_127
  store_step with ih.eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2deval s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_127 using

theorem case_128_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_128_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_128_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5feval_5fop as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.seq_eval_op) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_128
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5feval_5fop.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_128
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_128
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_128
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_128
  store_step with ih.eo__24eo_5fprog_5fseq_2deval_2dop s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_128 using

theorem case_129_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_129_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_129_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fsingleton_5finj as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.sets_singleton_inj) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_129
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fsingleton_5finj.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_129
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_129
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v3, x_v3, h_v3⟩ ⟨v4, x_v4, h_v4⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_129
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_a2 h_a3 h_v1 hinv2 s2 v1
  pat_same v4 v5 with h_v4 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_129
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v3 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v3 (by good_tac) as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a0 h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  have hn_v6 := state_proven_nth_ne_stuck_of h_v6 (by good_tac)
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v6 he_v7 hinv4 e_v7 s4 v6
  store_step with ih.eo__24eo_5fprog_5fsets_5fsingleton_5finj s5 v7 _ hinv5 h64 (hG.rem hrem) h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v7 hinv5 s5 v7
  case_done hinv6 hG with h_v8 in EoCases.__eo_cmd_step_proven.case_129 using hn_v6

theorem case_130_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_130_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_130_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fext as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.sets_ext) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_130
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fext.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_130
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_130
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v3, x_v3, h_v3⟩ ⟨v4, x_v4, h_v4⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_130
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_a2 h_a3 h_v1 hinv2 s2 v1
  pat_same v4 v5 with h_v4 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_130
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v3 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v3 (by good_tac) as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a0 h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  have hn_v6 := state_proven_nth_ne_stuck_of h_v6 (by good_tac)
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v6 he_v7 hinv4 e_v7 s4 v6
  store_step with ih.eo__24eo_5fprog_5fsets_5fext s5 v7 _ hinv5 h64 (hG.rem hrem) h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v7 hinv5 s5 v7
  case_done hinv6 hG with h_v8 in EoCases.__eo_cmd_step_proven.case_130 using hn_v6

theorem case_131_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_131_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_131_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fchoose_5fmember as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.sets_choose_member) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_131
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fchoose_5fmember.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_131
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_131
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_131
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_131
  store_step with ih.eo__24eo_5fprog_5fsets_5fchoose_5fmember s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_131 using

theorem case_132_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_132_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_132_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5feval_5fop as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.sets_eval_op) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_132
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5feval_5fop.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_132
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_132
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_132
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_132
  store_step with ih.eo__24eo_5fprog_5fsets_2deval_2dop s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_132 using

theorem case_133_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_133_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_133_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eubv_5fto_5fint_5frange as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ubv_to_int_range) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_133
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eubv_5fto_5fint_5frange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_133
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_133
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_133
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_133
  store_step with ih.eo__24eo_5fprog_5fubv_5fto_5fint_5frange s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_133 using

theorem case_134_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_134_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_134_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eubv_5fto_5fint_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ubv_to_int_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_134
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eubv_5fto_5fint_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_134
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_134
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_134
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_134
  store_step with ih.eo__24eo_5fprog_5fubv_2dto_2dint_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_134 using

theorem case_135_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_135_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_135_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eint_5fto_5fbv_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.int_to_bv_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_135
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eint_5fto_5fbv_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_135
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_135
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_135
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_135
  store_step with ih.eo__24eo_5fprog_5fint_2dto_2dbv_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_135 using

theorem case_136_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_136_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_136_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2einstantiate as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.instantiate) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_136
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2einstantiate.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_136
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_136
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_136
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_136
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_136
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5finstantiate s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_136 using hn_v9

theorem case_137_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_137_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_137_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eskolemize as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.skolemize) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_137
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eskolemize.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_137
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a2 h_a3 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a2 v1 with h_a2 h_v1 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_137
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v3, x_v3, h_v3⟩ ⟨v4, x_v4, h_v4⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_137
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v3 h_v4 dropping h_a2 h_a3 h_v1 hinv2 s2 v1
  pat_same v4 v5 with h_v4 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_137
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v3 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v3 (by good_tac) as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a0 h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  have hn_v6 := state_proven_nth_ne_stuck_of h_v6 (by good_tac)
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v6 he_v7 hinv4 e_v7 s4 v6
  store_step with ih.eo__24eo_5fprog_5fskolemize s5 v7 _ hinv5 h64 (hG.rem hrem) h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v7 hinv5 s5 v7
  case_done hinv6 hG with h_v8 in EoCases.__eo_cmd_step_proven.case_137 using hn_v6

theorem case_138_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_138_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_138_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eskolem_5fintro as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.skolem_intro) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_138
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eskolem_5fintro.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_138
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_138
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_138
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_138
  store_step with ih.eo__24eo_5fprog_5fskolem_5fintro s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_138 using

theorem case_139_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_139_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_139_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ealpha_5fequiv as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.alpha_equiv) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_139
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ealpha_5fequiv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_139
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_139
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_139
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_139
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_139
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_139
  store_step with ih.eo__24eo_5fprog_5falpha_5fequiv s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_139 using

theorem case_140_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_140_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_140_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fvar_5freordering as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_var_reordering) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_140
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fvar_5freordering.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_140
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_140
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_140
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_140
  store_step with ih.eo__24eo_5fprog_5fquant_5fvar_5freordering s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_140 using

theorem case_141_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_141_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_141_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eexists_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.exists_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_141
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eexists_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_141
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_141
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_141
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_141
  store_step with ih.eo__24eo_5fprog_5fexists_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_141 using

theorem case_142_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_142_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_142_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5funused_5fvars as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_unused_vars) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_142
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5funused_5fvars.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_142
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_142
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_142
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_142
  store_step with ih.eo__24eo_5fprog_5fquant_2dunused_2dvars s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_142 using

theorem case_143_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_143_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_143_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fmerge_5fprenex as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_merge_prenex) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_143
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fmerge_5fprenex.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_143
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_143
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_143
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_143
  store_step with ih.eo__24eo_5fprog_5fquant_2dmerge_2dprenex s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_143 using

theorem case_144_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_144_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_144_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fminiscope_5fand as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_miniscope_and) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_144
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fminiscope_5fand.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_144
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_144
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_144
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_144
  store_step with ih.eo__24eo_5fprog_5fquant_2dminiscope_2dand s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_144 using

theorem case_145_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_145_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_145_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fminiscope_5for as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_miniscope_or) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_145
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fminiscope_5for.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_145
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_145
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_145
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_145
  store_step with ih.eo__24eo_5fprog_5fquant_2dminiscope_2dor s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_145 using

theorem case_146_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_146_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_146_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fminiscope_5fite as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_miniscope_ite) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_146
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fminiscope_5fite.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_146
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_146
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_146
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_146
  store_step with ih.eo__24eo_5fprog_5fquant_2dminiscope_2dite s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_146 using

theorem case_147_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_147_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_147_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fvar_5felim_5feq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_var_elim_eq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_147
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fvar_5felim_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_147
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_147
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_147
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_147
  store_step with ih.eo__24eo_5fprog_5fquant_2dvar_2delim_2deq s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_147 using

theorem case_148_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_148_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_148_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2equant_5fdt_5fsplit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.quant_dt_split) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_148
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2equant_5fdt_5fsplit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_148
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_148
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_148
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_148
  store_step with ih.eo__24eo_5fprog_5fquant_2ddt_2dsplit s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_148 using

theorem case_149_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_149_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_149_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fsplit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_split) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_149
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fsplit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_149
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_149
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_149
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_149
  store_step with ih.eo__24eo_5fprog_5fdt_5fsplit s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_149 using

theorem case_150_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_150_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_150_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5finst as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_inst) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_150
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5finst.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_150
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_150
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_150
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_150
  store_step with ih.eo__24eo_5fprog_5fdt_5finst s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_150 using

theorem case_151_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_151_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_151_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcollapse_5fselector as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_collapse_selector) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_151
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcollapse_5fselector.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_151
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_151
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_151
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_151
  store_step with ih.eo__24eo_5fprog_5fdt_2dcollapse_2dselector s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_151 using

theorem case_152_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_152_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_152_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcollapse_5ftester as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_collapse_tester) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_152
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcollapse_5ftester.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_152
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_152
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_152
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_152
  store_step with ih.eo__24eo_5fprog_5fdt_2dcollapse_2dtester s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_152 using

theorem case_153_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_153_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_153_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcollapse_5ftester_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_collapse_tester_singleton) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_153
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcollapse_5ftester_5fsingleton.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_153
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_153
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_153
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_153
  store_step with ih.eo__24eo_5fprog_5fdt_2dcollapse_2dtester_2dsingleton s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_153 using

theorem case_154_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_154_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_154_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcons_5feq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_cons_eq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_154
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcons_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_154
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_154
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_154
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_154
  store_step with ih.eo__24eo_5fprog_5fdt_2dcons_2deq s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_154 using

theorem case_155_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_155_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_155_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcons_5feq_5fclash as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_cons_eq_clash) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_155
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcons_5feq_5fclash.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_155
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_155
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_155
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_155
  store_step with ih.eo__24eo_5fprog_5fdt_2dcons_2deq_2dclash s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_155 using

theorem case_156_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_156_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_156_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcycle as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_cycle) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_156
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcycle.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_156
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_156
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_156
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_156
  store_step with ih.eo__24eo_5fprog_5fdt_2dcycle s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_156 using

theorem case_157_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_157_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_157_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fcollapse_5fupdater as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_collapse_updater) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_157
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fcollapse_5fupdater.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_157
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_157
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_157
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_157
  store_step with ih.eo__24eo_5fprog_5fdt_2dcollapse_2dupdater s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_157 using

theorem case_158_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_158_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_158_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2edt_5fupdater_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.dt_updater_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_158
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edt_5fupdater_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_158
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_158
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_158
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_158
  store_step with ih.eo__24eo_5fprog_5fdt_2dupdater_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_158 using

theorem case_159_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_159_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_159_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fzero_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_div_total_zero_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_159
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fzero_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_159
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_159
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_159
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_159
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dreal s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_159 using

theorem case_160_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_160_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_160_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fzero_5fint as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_div_total_zero_int) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_160
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fzero_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_160
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_160
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_160
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_160
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dzero_2dint s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_160 using

theorem case_161_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_161_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_161_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_161
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_161
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_161
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_161
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_161
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_161
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_161
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_161 using hn_v12

theorem case_162_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_162_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_162_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total_one) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_162
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_162
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_162
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_162
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_162
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2done s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_162 using

theorem case_163_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_163_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_163_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fzero as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total_zero) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_163
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fzero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_163
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_163
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_163
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_163
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_163 using

theorem case_164_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_164_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_164_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fzero_5fnum as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total_zero_num) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_164
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fzero_5fnum.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_164
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dzero_2dnum s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_164 using

theorem case_165_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_165_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_165_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total_neg) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_165
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_165
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_165
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_165
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_165
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_165
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_165
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_165 using hn_v12

theorem case_166_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_166_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_166_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_mod_total) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_166
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_166
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_166
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_166
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_166 using hn_v12

theorem case_167_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_167_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_167_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fone as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_mod_total_one) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_167
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_167
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2done s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_167 using

theorem case_168_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_168_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_168_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fzero as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_mod_total_zero) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_168
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fzero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_168
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2dzero s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_168 using

theorem case_169_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_169_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_169_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fzero_5fnum as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_mod_total_zero_num) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_169
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fzero_5fnum.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_169
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2dzero_2dnum s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_169 using

theorem case_170_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_170_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_170_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_mod_total_neg) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_170
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_170
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2dneg s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_170 using hn_v12

theorem case_171_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_171_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_171_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fover_5fmod as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_div_total_over_mod) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_171
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fover_5fmod.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_171 using

theorem case_172_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_172_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_172_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5felim_5fgt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_elim_gt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_172
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_172 using

theorem case_173_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_173_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_173_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5felim_5flt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_elim_lt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_173
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5flt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dlt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_173 using

theorem case_174_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_174_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_174_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5felim_5fint_5fgt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_elim_int_gt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_174
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fint_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dint_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_174 using

theorem case_175_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_175_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_175_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5felim_5fint_5flt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_elim_int_lt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_175
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fint_5flt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dint_2dlt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_175 using

theorem case_176_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_176_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_176_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5felim_5fleq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_elim_leq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_176
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fleq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dleq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_176 using

theorem case_177_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_177_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_177_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fleq_5fnorm as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_leq_norm) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_177
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fleq_5fnorm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with ih.eo__24eo_5fprog_5farith_2dleq_2dnorm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_177 using

theorem case_178_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_178_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_178_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fgeq_5ftighten as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_geq_tighten) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_178
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5ftighten.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dtighten s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_178 using

theorem case_179_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_179_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_179_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5fint as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_geq_norm1_int) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_179
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_179 using

theorem case_180_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_180_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_180_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_geq_norm1_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_180
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_180 using

theorem case_181_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_181_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_181_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5feq_5felim_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_eq_elim_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_181
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5feq_5felim_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_181
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_181
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with ih.eo__24eo_5fprog_5farith_2deq_2delim_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_181 using

theorem case_182_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_182_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_182_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5feq_5felim_5fint as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_eq_elim_int) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_182
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5feq_5felim_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_182
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_182
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with ih.eo__24eo_5fprog_5farith_2deq_2delim_2dint s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_182 using

theorem case_183_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_183_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_183_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fto_5fint_5felim_5fto_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_to_int_elim_to_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_183
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fto_5fint_5felim_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_183
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with ih.eo__24eo_5fprog_5farith_2dto_2dint_2delim_2dto_2dreal s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_183 using

theorem case_184_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_184_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_184_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fis_5fint_5felim_5fto_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_is_int_elim_to_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_184
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fis_5fint_5felim_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_184
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with ih.eo__24eo_5fprog_5farith_2dis_2dint_2delim_2dto_2dreal s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_184 using

theorem case_185_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_185_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_185_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fdiv_5fint_5fto_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_div_int_to_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_185
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5fint_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_185 using

theorem case_186_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_186_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_186_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fint_5fto_5freal as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_div_total_int_to_real) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_186
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fint_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_186 using

theorem case_187_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_187_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_187_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5f1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_mod_over_mod_1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_187
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod_2d1 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_187 using hn_v12

theorem case_188_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_188_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_188_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmod_5fover_5fmod as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_mod_over_mod) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_188
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_188 using hn_v18

theorem case_189_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_189_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_189_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5fmult as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_mod_over_mod_mult) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_189
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5fmult.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod_2dmult s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_189 using hn_v18

theorem case_190_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_190_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_190_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmod_5ftwo_5fsquare_5f1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_mod_two_square_1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_190
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5ftwo_5fsquare_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dtwo_2dsquare_2d1 s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_190 using

theorem case_191_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_191_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_191_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmod_5ftwo_5fsquare as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_mod_two_square) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_191
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5ftwo_5fsquare.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v15 h_v16 hinv2 s2 v15 v16
  pat_same a3 v17 with h_a3 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dtwo_2dsquare s3 v2 v5 v8 v11 v14 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v17 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v17 v2 v5 v8
  case_done hinv4 hG with h_v18 in EoCases.__eo_cmd_step_proven.case_191 using

theorem case_192_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_192_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_192_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5feq_5fconflict as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_eq_conflict) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_192
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5feq_5fconflict.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_192
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2deq_2dconflict s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_192 using hn_v12

theorem case_193_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_193_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_193_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fint_5fgeq_5ftighten as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_int_geq_tighten) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_193
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fgeq_5ftighten.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dgeq_2dtighten s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_193 using hn_v18 hn_v20

theorem case_194_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_194_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_194_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fdivisible_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_divisible_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_194
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdivisible_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2ddivisible_2delim s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_194 using hn_v12

theorem case_195_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_195_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_195_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fabs_5feq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_abs_eq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_195
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2deq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_195 using

theorem case_196_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_196_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_196_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fabs_5fint_5fgt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_abs_int_gt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_196
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5fint_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2dint_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_196 using

theorem case_197_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_197_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_197_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fabs_5freal_5fgt as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_abs_real_gt) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_197
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5freal_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_197 using

theorem case_198_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_198_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_198_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fgeq_5fite_5flift as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_geq_ite_lift) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_198
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fite_5flift.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_198 using

theorem case_199_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_199_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_199_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fleq_5fite_5flift as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_leq_ite_lift) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_199
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fleq_5fite_5flift.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with ih.eo__24eo_5fprog_5farith_2dleq_2dite_2dlift s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_199 using

theorem case_200_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_200_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_200_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmin_5flt1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_min_lt1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_200
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmin_5flt1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with ih.eo__24eo_5fprog_5farith_2dmin_2dlt1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_200 using

theorem case_201_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_201_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_201_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmin_5flt2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_min_lt2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_201
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmin_5flt2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with ih.eo__24eo_5fprog_5farith_2dmin_2dlt2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_201 using

theorem case_202_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_202_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_202_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmax_5fgeq1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_max_geq1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_202
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmax_5fgeq1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with ih.eo__24eo_5fprog_5farith_2dmax_2dgeq1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_202 using

theorem case_203_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_203_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_203_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earith_5fmax_5fgeq2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.arith_max_geq2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_203
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmax_5fgeq2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with ih.eo__24eo_5fprog_5farith_2dmax_2dgeq2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_203 using

theorem case_204_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_204_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_204_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fread_5fover_5fwrite as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_read_over_write) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_204
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_204 using

theorem case_205_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_205_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_205_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fread_5fover_5fwrite2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_read_over_write2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_205
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite2 s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_205 using hn_v18

theorem case_206_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_206_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_206_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fstore_5foverwrite as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_store_overwrite) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_206
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5foverwrite.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2doverwrite s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_206 using

theorem case_207_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_207_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_207_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fstore_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_store_self) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_207
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_207
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_207
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_207 using

theorem case_208_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_208_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_208_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fread_5fover_5fwrite_5fsplit as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_read_over_write_split) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_208
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite_5fsplit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite_2dsplit s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_208 using

theorem case_209_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_209_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_209_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2earray_5fstore_5fswap as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.array_store_swap) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_209
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5fswap.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2dswap s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_209 using hn_v21

theorem case_210_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_210_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_210_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fdouble_5fnot_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_double_not_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_210
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fdouble_5fnot_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_210
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with ih.eo__24eo_5fprog_5fbool_2ddouble_2dnot_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_210 using

theorem case_211_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_211_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_211_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fnot_5ftrue as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_not_true) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_211
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_211
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_211
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dtrue s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_211 using hn_v9

theorem case_212_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_212_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_212_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fnot_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_not_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_212
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_212
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_212
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dfalse s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_212 using hn_v9

theorem case_213_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_213_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_213_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5feq_5ftrue as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_eq_true) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_213
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_213
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dtrue s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_213 using

theorem case_214_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_214_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_214_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5feq_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_eq_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_214
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_214
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dfalse s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_214 using

theorem case_215_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_215_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_215_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5feq_5fnrefl as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_eq_nrefl) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_215
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5fnrefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_215
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dnrefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_215 using

theorem case_216_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_216_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_216_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimpl_5ffalse1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_impl_false1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_216
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ffalse1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_216
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dfalse1 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_216 using

theorem case_217_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_217_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_217_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimpl_5ffalse2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_impl_false2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_217
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ffalse2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_217
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dfalse2 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_217 using

theorem case_218_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_218_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_218_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimpl_5ftrue1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_impl_true1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_218
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ftrue1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dtrue1 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_218 using

theorem case_219_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_219_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_219_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimpl_5ftrue2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_impl_true2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_219
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ftrue2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dtrue2 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_219 using

theorem case_220_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_220_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_220_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimpl_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_impl_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_220
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_220 using

theorem case_221_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_221_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_221_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fdual_5fimpl_5feq as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_dual_impl_eq) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_221
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fdual_5fimpl_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with ih.eo__24eo_5fprog_5fbool_2ddual_2dimpl_2deq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_221 using

theorem case_222_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_222_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_222_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fand_5fconf as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_and_conf) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_222
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fconf.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dconf s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_222 using

theorem case_223_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_223_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_223_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fand_5fconf2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_and_conf2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_223
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fconf2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dconf2 s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_223 using

theorem case_224_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_224_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_224_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5for_5ftaut as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_or_taut) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_224
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5ftaut.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dtaut s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_224 using

theorem case_225_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_225_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_225_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5for_5ftaut2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_or_taut2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_225
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5ftaut2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dtaut2 s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_225 using

theorem case_226_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_226_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_226_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5for_5fde_5fmorgan as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_or_de_morgan) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_226
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_226 using

theorem case_227_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_227_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_227_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimplies_5fde_5fmorgan as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_implies_de_morgan) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_227
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimplies_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_227
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_227
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with ih.eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_227 using

theorem case_228_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_228_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_228_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fand_5fde_5fmorgan as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_and_de_morgan) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_228
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dde_2dmorgan s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_228 using

theorem case_229_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_229_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_229_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5for_5fand_5fdistrib as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_or_and_distrib) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_229
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5fand_5fdistrib.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v15 h_v16 hinv2 s2 v15 v16
  pat_same a3 v17 with h_a3 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib s3 v2 v5 v8 v11 v14 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v17 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v17 v2 v5 v8
  case_done hinv4 hG with h_v18 in EoCases.__eo_cmd_step_proven.case_229 using

theorem case_230_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_230_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_230_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fimplies_5for_5fdistrib as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_implies_or_distrib) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_230
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimplies_5for_5fdistrib.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with ih.eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_230 using

theorem case_231_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_231_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_231_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5frefl as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_refl) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_231
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5frefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_231
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2drefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_231 using

theorem case_232_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_232_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_232_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5fnrefl as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_nrefl) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_232
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5fnrefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_232
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dnrefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_232 using

theorem case_233_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_233_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_233_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_233
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_233
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dfalse s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_233 using

theorem case_234_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_234_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_234_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5ftrue as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_true) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_234
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_234
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dtrue s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_234 using

theorem case_235_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_235_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_235_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5fcomm as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_comm) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_235
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5fcomm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dcomm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_235 using

theorem case_236_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_236_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_236_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fxor_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_xor_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_236
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_236 using

theorem case_237_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_237_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_237_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fnot_5fxor_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_not_xor_elim) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_237
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5fxor_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_237 using

theorem case_238_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_238_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_238_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fnot_5feq_5felim1 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_not_eq_elim1) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_238
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5feq_5felim1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_238 using

theorem case_239_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_239_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_239_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2ebool_5fnot_5feq_5felim2 as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.bool_not_eq_elim2) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_239
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5feq_5felim2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_239 using

theorem case_240_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_240_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_240_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eite_5fneg_5fbranch as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ite_neg_branch) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_240
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fneg_5fbranch.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fite_2dneg_2dbranch s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_240 using hn_v15

theorem case_241_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_241_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_241_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eite_5fthen_5ftrue as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ite_then_true) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_241
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dtrue s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_241 using

theorem case_242_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_242_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_242_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eite_5felse_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ite_else_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_242
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dfalse s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_242 using

theorem case_243_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_243_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_243_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24emb_5fr_2eite_5fthen_5ffalse as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.CRule.ite_then_false) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_cmd_step_proven.case_243
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dfalse s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_243 using

end pathos_compiled_checker
