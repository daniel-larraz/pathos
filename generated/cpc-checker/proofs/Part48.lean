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

theorem case_0_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_0_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2echain_5fresolution as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.chain_resolution) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_0
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2echain_5fresolution.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_0
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_0
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_0
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_0
  store_step with ih.eo__24eo_5ftranslatable_5flist s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5flist s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_0 using

theorem case_1_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_1_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2echain_5fresolution as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.chain_resolution) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_1
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2echain_5fresolution.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_1
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_1 using

theorem case_2_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_2_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2echain_5fm_5fresolution as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.chain_m_resolution) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_2
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2echain_5fm_5fresolution.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_2
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_2
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_2
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_2
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5flist s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5flist s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_2 using

theorem case_3_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_3_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2echain_5fm_5fresolution as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.chain_m_resolution) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_3
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2echain_5fm_5fresolution.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_3
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_3 using

theorem case_4_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_4_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eexists_5fstring_5flength as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.exists_string_length) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_4
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eexists_5fstring_5flength.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_4
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_4
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_4
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_4
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_4
  store_step with ih.eo__24eo_5ftranslatable_5ftype s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_4 using

theorem case_5_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_5_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eexists_5fstring_5flength as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.exists_string_length) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_5
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eexists_5fstring_5flength.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_5
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_5 using

theorem case_6_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_6_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2einstantiate as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.instantiate) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_6
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2einstantiate.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_6
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_6
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_6
  store_step with ih.eo__24eo_5ftranslatable_5flist s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_translatable_rule_args.case_6 using

theorem case_7_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_7_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2einstantiate as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.instantiate) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_7
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2einstantiate.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_7
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_7 using

theorem case_8_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_8_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2ealpha_5fequiv as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.alpha_equiv) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_8
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ealpha_5fequiv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_8
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_8
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_8
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_8
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_8
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5flist s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5flist s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_8 using

theorem case_9_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_9_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2ealpha_5fequiv as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.alpha_equiv) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_9
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2ealpha_5fequiv.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_9
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_9 using

theorem case_10_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_10_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5feq_5fsingleton_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_eq_singleton_emp) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_10
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5feq_5fsingleton_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_10
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_10
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_10
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_10
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_10
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_10 using

theorem case_11_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_11_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5feq_5fsingleton_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_eq_singleton_emp) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_11
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5feq_5fsingleton_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_11
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_11 using

theorem case_12_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_12_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_12_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fmember_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_member_singleton) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_12
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5fsingleton.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_12
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_12
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_12
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_12
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5felem s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_12 using

theorem case_13_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_13_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_13_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fmember_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_member_singleton) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_13
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5fsingleton.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_13
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_13 using

theorem case_14_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_14_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_14_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fmember_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_member_emp) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_14
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_14
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_14
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_14
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_14
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_14
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_14 using

theorem case_15_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_15_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_15_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fmember_5femp as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_member_emp) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_15
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fmember_5femp.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_15
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_15 using

theorem case_16_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_16_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_16_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5finter_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_inter_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_16
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_16
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_16
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_16
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_16
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_16
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_16 using

theorem case_17_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_17_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_17_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5finter_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_inter_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_17
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_17
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_17 using

theorem case_18_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_18_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_18_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5finter_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_inter_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_18
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_18
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_18
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_18
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_18
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_18
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_18 using

theorem case_19_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_19_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_19_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5finter_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_inter_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_19
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5finter_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_19
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_19 using

theorem case_20_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_20_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_20_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_20
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_20
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_20
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_20
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_20
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_20
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_20 using

theorem case_21_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_21_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_21_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_21
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_21
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_21 using

theorem case_22_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_22_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_22_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_22
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_22
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_22
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_22
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_22
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_22
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_22 using

theorem case_23_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_23_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_23_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_23
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_23
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_23 using

theorem case_24_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_24_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_24_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5funion_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_union_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_24
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_24
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_24
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_24
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_24
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_24
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_24 using

theorem case_25_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_25_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_25_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5funion_5femp1 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_union_emp1) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_25
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_25
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_25 using

theorem case_26_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_26_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_26_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5funion_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_union_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_26
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_26
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_26
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_26
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_26
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_26
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_26 using

theorem case_27_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_27_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_27_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5funion_5femp2 as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_union_emp2) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_27
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5funion_5femp2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_27
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_27 using

theorem case_28_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_28_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_28_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fchoose_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_choose_singleton) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_28
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fchoose_5fsingleton.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_28
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_28
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_28
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5felem s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_translatable_rule_args.case_28 using

theorem case_29_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_29_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_29_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fchoose_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_choose_singleton) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_29
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fchoose_5fsingleton.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_29
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_29 using

theorem case_30_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_30_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_30_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_self) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_30
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_30
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_30
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_30
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_30
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5ftype s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_30 using

theorem case_31_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_31_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_31_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fminus_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_minus_self) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_31
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fminus_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_31
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_31 using

theorem case_32_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_32_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_32_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fis_5fempty_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_is_empty_elim) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_32
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fis_5fempty_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_32
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_32
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_32
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_32
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5ftype s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_32 using

theorem case_33_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_33_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_33_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2esets_5fis_5fempty_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.sets_is_empty_elim) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_33
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2esets_5fis_5fempty_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_33
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_33 using

theorem case_34_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_34_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_34_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_range) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_34
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_34
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_34
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_34
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_34
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_34
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_34
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_34 using

theorem case_35_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_35_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_35_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_range) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_35
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_35
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_35 using

theorem case_36_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_36_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_36_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_start) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_36
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_36
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_36
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_36
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_36
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_36
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_36
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_36 using

theorem case_37_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_37_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_37_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_start) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_37
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_37
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_37 using

theorem case_38_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_38_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_38_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_start_neg) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_38
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_38
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_38
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_38
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_38
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_38
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_38
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_38 using

theorem case_39_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_39_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_39_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_empty_start_neg) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_39
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_39
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_39 using

theorem case_40_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_40_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_40_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_substr_start_geq_len) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_40
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_40
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a0 h_a1 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_40
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v5 h_v8 h_v11 h_v14 h_v17 dropping h_v18 h_v19 h_v2 hinv2 s2 v18 v19 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v8 h_v11 h_v14 h_v17 h_v20 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5fterm s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v14 h_v17 h_v20 h_v21 h_v22 dropping h_v11 hinv5 s5 v11
  store_step with ih.eo__24eo_5ftranslatable_5fterm s6 v14 _ hinv6 h64 (hG.rem hrem) h_v14 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_v17 h_v20 h_v21 h_v22 h_v23 dropping h_v14 hinv6 s6 v14
  store_step with ih.eo__24eo_5ftranslatable_5ftype s7 v17 _ hinv7 h64 (hG.rem hrem) h_v17 as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_v20 h_v21 h_v22 h_v23 h_v24 dropping h_v17 hinv7 s7 v17
  step as ⟨e_v26, he_v26⟩
  store_step with Store.native_spec_and s8 e_v26 (by rw [he_v26]; rfl) h_v24 h_v25 hinv8 h64 as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_v20 h_v21 h_v22 h_v23 dropping h_v24 h_v25 he_v26 hinv8 e_v26 s8 v24 v25
  rw [← Bridge.native_and] at h_v26
  step as ⟨e_v27, he_v27⟩
  store_step with Store.native_spec_and s9 e_v27 (by rw [he_v27]; rfl) h_v23 h_v26 hinv9 h64 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying h_v20 h_v21 h_v22 dropping h_v23 h_v26 he_v27 hinv9 e_v27 s9 v23 v26
  rw [← Bridge.native_and] at h_v27
  step as ⟨e_v28, he_v28⟩
  store_step with Store.native_spec_and s10 e_v28 (by rw [he_v28]; rfl) h_v22 h_v27 hinv10 h64 as ⟨v28, s11, hinv11, h_v28⟩ growing hG carrying h_v20 h_v21 dropping h_v22 h_v27 he_v28 hinv10 e_v28 s10 v22 v27
  rw [← Bridge.native_and] at h_v28
  step as ⟨e_v29, he_v29⟩
  store_step with Store.native_spec_and s11 e_v29 (by rw [he_v29]; rfl) h_v21 h_v28 hinv11 h64 as ⟨v29, s12, hinv12, h_v29⟩ growing hG carrying h_v20 dropping h_v21 h_v28 he_v29 hinv11 e_v29 s11 v21 v28
  rw [← Bridge.native_and] at h_v29
  step as ⟨e_v30, he_v30⟩
  store_step with Store.native_spec_and s12 e_v30 (by rw [he_v30]; rfl) h_v20 h_v29 hinv12 h64 as ⟨v30, s13, hinv13, h_v30⟩ growing hG carrying dropping h_v20 h_v29 he_v30 hinv12 e_v30 s12 v20 v29
  rw [← Bridge.native_and] at h_v30
  case_done hinv13 hG with h_v30 in EoCases.__eo_translatable_rule_args.case_40 using

theorem case_41_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_41_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_41_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_substr_start_geq_len) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_41
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_41
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_41 using

theorem case_42_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_42_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_42_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_concat_unify_base) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_42
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_42
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_42
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_42
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_42
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_42
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_42
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_42 using

theorem case_43_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_43_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_43_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_concat_unify_base) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_43
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_43
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_43 using

theorem case_44_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_44_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_44_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_concat_unify_base_rev) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_44
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_44
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_44
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_44
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_44
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_44
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_44
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_44 using

theorem case_45_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_45_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_45_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_concat_unify_base_rev) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_45
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_45
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_45 using

theorem case_46_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_46_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_46_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5fchar as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_contains_char) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_46
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5fchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_46
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_46
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_46
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_46
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_46
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_46 using

theorem case_47_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_47_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_47_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fcontains_5fchar as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_contains_char) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_47
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fcontains_5fchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_47
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_47 using

theorem case_48_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_48_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_48_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_len_eq_zero_concat_rec) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_48
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_48
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_48
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_48
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_48
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_48
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a0 h_a1 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_48
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v8 h_v11 dropping h_v12 h_v13 h_v2 hinv2 s2 v12 v13 v2
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v8 h_v11 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5fterm s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v11 h_v14 h_v15 dropping h_v8 hinv4 s4 v8
  store_step with ih.eo__24eo_5ftranslatable_5ftype s5 v11 _ hinv5 h64 (hG.rem hrem) h_v11 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v14 h_v15 h_v16 dropping h_v11 hinv5 s5 v11
  step as ⟨e_v18, he_v18⟩
  store_step with Store.native_spec_and s6 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v14 h_v15 dropping h_v16 h_v17 he_v18 hinv6 e_v18 s6 v16 v17
  rw [← Bridge.native_and] at h_v18
  step as ⟨e_v19, he_v19⟩
  store_step with Store.native_spec_and s7 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv7 h64 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v14 dropping h_v15 h_v18 he_v19 hinv7 e_v19 s7 v15 v18
  rw [← Bridge.native_and] at h_v19
  step as ⟨e_v20, he_v20⟩
  store_step with Store.native_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v14 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v14 h_v19 he_v20 hinv8 e_v20 s8 v14 v19
  rw [← Bridge.native_and] at h_v20
  case_done hinv9 hG with h_v20 in EoCases.__eo_translatable_rule_args.case_48 using

theorem case_49_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_49_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_49_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_len_eq_zero_concat_rec) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_49
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_49
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_49 using

theorem case_50_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_50_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_50_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_len_eq_zero_base) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_50
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_50
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_50
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_50
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_50
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5ftype s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_50 using

theorem case_51_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_51_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_51_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_len_eq_zero_base) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_51
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_51
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_51 using

theorem case_52_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_52_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_52_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_indexof_self) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_52
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_52
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_52
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_52
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_52
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_52
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_52 using

theorem case_53_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_53_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_53_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5findexof_5fself as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_indexof_self) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_53
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5findexof_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_53
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_53 using

theorem case_54_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_54_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_54_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_char_start_eq_len) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_54
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_54
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_54
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_54
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_54
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 h_v8 h_v9 dropping h_a0 h_a1 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_54
  store_step with ih.eo__24eo_5ftranslatable_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 h_v2 h_v9 hinv2 s2 v10 v2 v9
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftranslatable_5ftype s4 v8 _ hinv4 h64 (hG.rem hrem) h_v8 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v11 h_v12 dropping h_v8 hinv4 s4 v8
  step as ⟨e_v14, he_v14⟩
  store_step with Store.native_spec_and s5 e_v14 (by rw [he_v14]; rfl) h_v12 h_v13 hinv5 h64 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v11 dropping h_v12 h_v13 he_v14 hinv5 e_v14 s5 v12 v13
  rw [← Bridge.native_and] at h_v14
  step as ⟨e_v15, he_v15⟩
  store_step with Store.native_spec_and s6 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying dropping h_v11 h_v14 he_v15 hinv6 e_v15 s6 v11 v14
  rw [← Bridge.native_and] at h_v15
  case_done hinv7 hG with h_v15 in EoCases.__eo_translatable_rule_args.case_54 using

theorem case_55_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_55_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_55_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.str_substr_char_start_eq_len) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_55
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_55
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_55 using

theorem case_56_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_56_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_56_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5flen_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_len_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_56
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5flen_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_56
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_56
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_56
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5felem s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_translatable_rule_args.case_56 using

theorem case_57_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_57_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_57_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5flen_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_len_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_57
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5flen_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_57
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_57 using

theorem case_58_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_58_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_58_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5fnth_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_nth_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_58
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5fnth_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_58
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_58
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_58
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5felem s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_translatable_rule_args.case_58 using

theorem case_59_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_59_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_59_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5fnth_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_nth_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_59
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5fnth_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_59
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_59 using

theorem case_60_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_60_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_60_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5frev_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_rev_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_60
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5frev_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_60
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_60
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_60
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5felem s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_translatable_rule_args.case_60 using

theorem case_61_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_61_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_61_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2eseq_5frev_5funit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.seq_rev_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_61
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2eseq_5frev_5funit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_61
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_61 using

theorem case_62_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_62_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_62_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2edistinct_5fbinary_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.distinct_binary_elim) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_62
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edistinct_5fbinary_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_62
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a1 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_62
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_translatable_rule_args.case_62
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_translatable_rule_args.case_62
  store_step with ih.eo__24eo_5ftranslatable_5fwf_5fterm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v2 h_v6 h_v7 hinv2 s2 v2 v6 v7
  store_step with ih.eo__24eo_5ftranslatable_5fterm s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_v5 hinv3 s3 v5
  step as ⟨e_v10, he_v10⟩
  store_step with Store.native_spec_and s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  rw [← Bridge.native_and] at h_v10
  case_done hinv5 hG with h_v10 in EoCases.__eo_translatable_rule_args.case_62 using

theorem case_63_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_63_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_63_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5fr_2edistinct_5fbinary_5felim as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.CRule.distinct_binary_elim) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_CRule, Embed.enc_CRule])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_rule_args.case_63
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5fr_2edistinct_5fbinary_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_rule_args.case_63
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_rule_args.case_63 using

theorem case_64_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    case_64_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_64_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftranslatable_5fargs s a1 _ hinv h64 hrem h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a1
  case_done hinv1 hG with h_v0 in EoCases.__eo_translatable_rule_args.case_64 using

theorem cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0⟩ using
  group_step with case_1_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_1⟩ using hl_0
  group_step with case_2_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_2⟩ using hl_0 hl_1
  group_step with case_3_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_3⟩ using hl_0 hl_1 hl_2
  group_step with case_4_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_4⟩ using hl_0 hl_1 hl_2 hl_3
  group_step with case_5_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_5⟩ using hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with case_6_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_6⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with case_7_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_8⟩ using
  group_step with case_9_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_9⟩ using hl_8
  group_step with case_10_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_10⟩ using hl_8 hl_9
  group_step with case_11_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_11⟩ using hl_8 hl_9 hl_10
  group_step with case_12_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_12⟩ using hl_8 hl_9 hl_10 hl_11
  group_step with case_13_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_13⟩ using hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with case_14_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] from rfl)
    otherwise ⟨hl_14⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with case_15_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_16_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_16⟩ using
  group_step with case_17_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_17⟩ using hl_16
  group_step with case_18_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_18⟩ using hl_16 hl_17
  group_step with case_19_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_19⟩ using hl_16 hl_17 hl_18
  group_step with case_20_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_20⟩ using hl_16 hl_17 hl_18 hl_19
  group_step with case_21_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_21⟩ using hl_16 hl_17 hl_18 hl_19 hl_20
  group_step with case_22_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] from rfl)
    otherwise ⟨hl_22⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21
  group_step with case_23_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22
  group_none hinv8 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩

theorem cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_24_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_24⟩ using
  group_step with case_25_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_25⟩ using hl_24
  group_step with case_26_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_26⟩ using hl_24 hl_25
  group_step with case_27_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_27⟩ using hl_24 hl_25 hl_26
  group_step with case_28_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_28⟩ using hl_24 hl_25 hl_26 hl_27
  group_step with case_29_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_29⟩ using hl_24 hl_25 hl_26 hl_27 hl_28
  group_step with case_30_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] from rfl)
    otherwise ⟨hl_30⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29
  group_step with case_31_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_31⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30
  group_none hinv8 hG with ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

theorem cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_32_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_32⟩ using
  group_step with case_33_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_33⟩ using hl_32
  group_step with case_34_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_34⟩ using hl_32 hl_33
  group_step with case_35_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_35⟩ using hl_32 hl_33 hl_34
  group_step with case_36_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_36⟩ using hl_32 hl_33 hl_34 hl_35
  group_step with case_37_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_37⟩ using hl_32 hl_33 hl_34 hl_35 hl_36
  group_step with case_38_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] from rfl)
    otherwise ⟨hl_38⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37
  group_step with case_39_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_39⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38
  group_none hinv8 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩

theorem cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_40_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_40⟩ using
  group_step with case_41_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_41⟩ using hl_40
  group_step with case_42_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_42⟩ using hl_40 hl_41
  group_step with case_43_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_43⟩ using hl_40 hl_41 hl_42
  group_step with case_44_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_44⟩ using hl_40 hl_41 hl_42 hl_43
  group_step with case_45_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_45⟩ using hl_40 hl_41 hl_42 hl_43 hl_44
  group_step with case_46_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] from rfl)
    otherwise ⟨hl_46⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45
  group_step with case_47_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_47⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46
  group_none hinv8 hG with ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

theorem cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_48_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_48⟩ using
  group_step with case_49_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_49⟩ using hl_48
  group_step with case_50_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_50⟩ using hl_48 hl_49
  group_step with case_51_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_51⟩ using hl_48 hl_49 hl_50
  group_step with case_52_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_52⟩ using hl_48 hl_49 hl_50 hl_51
  group_step with case_53_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_53⟩ using hl_48 hl_49 hl_50 hl_51 hl_52
  group_step with case_54_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] from rfl)
    otherwise ⟨hl_54⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53
  group_step with case_55_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_55⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54
  group_none hinv8 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩

theorem cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_56_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_56⟩ using
  group_step with case_57_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_57⟩ using hl_56
  group_step with case_58_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_58⟩ using hl_56 hl_57
  group_step with case_59_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_59⟩ using hl_56 hl_57 hl_58
  group_step with case_60_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_60⟩ using hl_56 hl_57 hl_58 hl_59
  group_step with case_61_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_61⟩ using hl_56 hl_57 hl_58 hl_59 hl_60
  group_step with case_62_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_62⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61
  group_step with case_63_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_63⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62
  group_none hinv8 hG with ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with case_64_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_64⟩ using
  group_none hinv1 hG with hl_64

theorem cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1 = none ∧ EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using
  group_step with cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  group_step with cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15
  group_step with cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23
  group_step with cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31
  group_step with cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39
  group_step with cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] from rfl)
    otherwise ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47
  group_step with cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15, hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31, hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39, hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47, hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55, hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  group_step with cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_64⟩ using
  group_none hinv1 hG with hl_64

/-- logos's `__eo_translatable_rule_args` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5frule_5fargs.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_translatable_rule_args x_a0 x_a1 =
      (firstSome [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] HasStuck.stuck) := by
  logos_eq_large

theorem body_eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftranslatable_5frule_5fargs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_rule_args x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5frule_5fargs.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5ftranslatable_5frule_5fargs
  have hG := Store.Grows.refl s
  body_group_step with cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] = [] ++ [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15, hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31, hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39, hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47, hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55, hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩ using
  body_group_step with cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] = [EoCases.__eo_translatable_rule_args.case_0 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_1 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_2 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_3 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_4 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_5 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_6 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_7 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_8 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_9 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_10 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_11 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_12 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_13 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_14 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_15 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_16 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_17 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_18 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_19 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_20 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_21 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_22 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_23 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_24 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_25 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_26 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_27 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_28 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_29 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_30 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_31 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_32 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_33 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_34 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_35 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_36 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_37 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_38 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_39 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_40 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_41 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_42 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_43 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_44 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_45 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_46 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_47 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_48 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_49 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_50 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_51 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_52 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_53 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_54 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_55 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_56 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_57 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_58 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_59 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_60 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_61 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_62 x_a0 x_a1, EoCases.__eo_translatable_rule_args.case_63 x_a0 x_a1] ++ [EoCases.__eo_translatable_rule_args.case_64 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_64⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62 hl_63
  body_stuck hinv2 hG using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14 hl_15 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30 hl_31 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46 hl_47 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62 hl_63 hl_64 in EoCases.__eo_translatable_rule_args.case_0 EoCases.__eo_translatable_rule_args.case_1 EoCases.__eo_translatable_rule_args.case_2 EoCases.__eo_translatable_rule_args.case_3 EoCases.__eo_translatable_rule_args.case_4 EoCases.__eo_translatable_rule_args.case_5 EoCases.__eo_translatable_rule_args.case_6 EoCases.__eo_translatable_rule_args.case_7 EoCases.__eo_translatable_rule_args.case_8 EoCases.__eo_translatable_rule_args.case_9 EoCases.__eo_translatable_rule_args.case_10 EoCases.__eo_translatable_rule_args.case_11 EoCases.__eo_translatable_rule_args.case_12 EoCases.__eo_translatable_rule_args.case_13 EoCases.__eo_translatable_rule_args.case_14 EoCases.__eo_translatable_rule_args.case_15 EoCases.__eo_translatable_rule_args.case_16 EoCases.__eo_translatable_rule_args.case_17 EoCases.__eo_translatable_rule_args.case_18 EoCases.__eo_translatable_rule_args.case_19 EoCases.__eo_translatable_rule_args.case_20 EoCases.__eo_translatable_rule_args.case_21 EoCases.__eo_translatable_rule_args.case_22 EoCases.__eo_translatable_rule_args.case_23 EoCases.__eo_translatable_rule_args.case_24 EoCases.__eo_translatable_rule_args.case_25 EoCases.__eo_translatable_rule_args.case_26 EoCases.__eo_translatable_rule_args.case_27 EoCases.__eo_translatable_rule_args.case_28 EoCases.__eo_translatable_rule_args.case_29 EoCases.__eo_translatable_rule_args.case_30 EoCases.__eo_translatable_rule_args.case_31 EoCases.__eo_translatable_rule_args.case_32 EoCases.__eo_translatable_rule_args.case_33 EoCases.__eo_translatable_rule_args.case_34 EoCases.__eo_translatable_rule_args.case_35 EoCases.__eo_translatable_rule_args.case_36 EoCases.__eo_translatable_rule_args.case_37 EoCases.__eo_translatable_rule_args.case_38 EoCases.__eo_translatable_rule_args.case_39 EoCases.__eo_translatable_rule_args.case_40 EoCases.__eo_translatable_rule_args.case_41 EoCases.__eo_translatable_rule_args.case_42 EoCases.__eo_translatable_rule_args.case_43 EoCases.__eo_translatable_rule_args.case_44 EoCases.__eo_translatable_rule_args.case_45 EoCases.__eo_translatable_rule_args.case_46 EoCases.__eo_translatable_rule_args.case_47 EoCases.__eo_translatable_rule_args.case_48 EoCases.__eo_translatable_rule_args.case_49 EoCases.__eo_translatable_rule_args.case_50 EoCases.__eo_translatable_rule_args.case_51 EoCases.__eo_translatable_rule_args.case_52 EoCases.__eo_translatable_rule_args.case_53 EoCases.__eo_translatable_rule_args.case_54 EoCases.__eo_translatable_rule_args.case_55 EoCases.__eo_translatable_rule_args.case_56 EoCases.__eo_translatable_rule_args.case_57 EoCases.__eo_translatable_rule_args.case_58 EoCases.__eo_translatable_rule_args.case_59 EoCases.__eo_translatable_rule_args.case_60 EoCases.__eo_translatable_rule_args.case_61 EoCases.__eo_translatable_rule_args.case_62 EoCases.__eo_translatable_rule_args.case_63 EoCases.__eo_translatable_rule_args.case_64 splitting x_a0 x_a1

theorem eo__24eo_5ftranslatable_5frule_5fargs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5frule_5fargs.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftranslatable_5frule_5fargs
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5frule_5fargs s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_translatable_rule_args x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5frule_5fargs_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fsmt_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fsmt_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_smt_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_smt_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fsmt_5ftype
  have hG := Store.Grows.refl s
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5ftsm_2eNone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Smtm.SmtType.None) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_SmtType, Embed.enc_SmtType])
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_smt_type.case_0
  simp only [ite_true]
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_smt_type.case_0
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_smt_type.case_0 using

theorem case_1_eo__24eo_5ftranslatable_5fsmt_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_1_eo__24eo_5ftranslatable_5fsmt_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_smt_type.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_smt_type.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eo_5ftranslatable_5fsmt_5ftype
  have hG := Store.Grows.refl s
  store_step with Store.native_bool_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__eo_translatable_smt_type.case_1 using

/-- logos's `__eo_translatable_smt_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fsmt_5ftype.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_smt_type x_a0 =
      (firstSome [EoCases.__eo_translatable_smt_type.case_0 x_a0, EoCases.__eo_translatable_smt_type.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_smt_type
  unfold EoCases.__eo_translatable_smt_type.case_0 EoCases.__eo_translatable_smt_type.case_1
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fsmt_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fsmt_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_smt_type x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fsmt_5ftype.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fsmt_5ftype
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fsmt_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  case_step with case_1_eo__24eo_5ftranslatable_5fsmt_5ftype_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hc0
  body_stuck hinv2 hG using hc0 hc1 in EoCases.__eo_translatable_smt_type.case_0 EoCases.__eo_translatable_smt_type.case_1 splitting x_a0

theorem eo__24eo_5ftranslatable_5fsmt_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fsmt_5ftype.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fsmt_5ftype
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fsmt_5ftype s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_smt_type x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fsmt_5ftype_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
