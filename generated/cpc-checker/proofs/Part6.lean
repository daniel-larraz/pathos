module
public import $PROOFS$.Head
public import $PROOFS$.Part5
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_164
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_164
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_164
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_164
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dneg s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_164 using hn_v12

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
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
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_166
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_166
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2done s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_166 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fzero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_167
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_167
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2dzero s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fmod_5ftotal_5fneg.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_168
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_168
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_168
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_168
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dmod_2dtotal_2dneg s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_168 using hn_v12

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fdiv_5ftotal_5fover_5fmod.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_169
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_169
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_169
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2ddiv_2dtotal_2dover_2dmod s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_169 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_170
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_170 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5flt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_171
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dlt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fint_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_172
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dint_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fint_5flt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_173
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dint_2dlt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5felim_5fleq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_174
  store_step with ih.eo__24eo_5fprog_5farith_2delim_2dleq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fleq_5fnorm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_175
  store_step with ih.eo__24eo_5fprog_5farith_2dleq_2dnorm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5ftighten.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_176
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dtighten s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_177
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dint s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fnorm1_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_178
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dnorm1_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5feq_5felim_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_179
  store_step with ih.eo__24eo_5fprog_5farith_2deq_2delim_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5feq_5felim_5fint.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_180
  store_step with ih.eo__24eo_5fprog_5farith_2deq_2delim_2dint s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fto_5fint_5felim_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_181
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_181
  store_step with ih.eo__24eo_5fprog_5farith_2dto_2dint_2delim_2dto_2dreal s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_181 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fis_5fint_5felim_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_182
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_182
  store_step with ih.eo__24eo_5fprog_5farith_2dis_2dint_2delim_2dto_2dreal s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_182 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5fint_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_183
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_183
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_183
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dint_2dto_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_183 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdiv_5ftotal_5fint_5fto_5freal.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_184
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_184
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_184
  store_step with ih.eo__24eo_5fprog_5farith_2ddiv_2dtotal_2dint_2dto_2dreal s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_184 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_185
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_185
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod_2d1 s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_185 using hn_v12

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_186
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_186
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_186 using hn_v18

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmod_5fover_5fmod_5fmult.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_187
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_187
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farith_2dmod_2dover_2dmod_2dmult s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_187 using hn_v18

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5feq_5fconflict.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_188
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_188
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2deq_2dconflict s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_188 using hn_v12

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fint_5fgeq_5ftighten.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_189
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v13 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v15 h_v16 dropping h_a3 h_v10 h_v13 h_v9 hinv2 s2 v10 v13 v9
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_189
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v12 h_v16 h_v17 hinv3 s3 v12 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v15 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v15 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_a0 h_v15 hinv5 s5 v15
  have hn_v20 := state_proven_nth_ne_stuck_of h_v20 (by good_tac)
  step as ⟨e_v21, he_v21⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v21 (by rw [he_v21]; rfl) h_v20 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v19 dropping h_v20 he_v21 hinv6 e_v21 s6 v20
  store_step with ih.eo__24eo_5fprog_5farith_2dint_2dgeq_2dtighten s7 v2 v5 v8 v19 v21 _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v19 h_v21 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying dropping h_v19 h_v2 h_v21 h_v5 h_v8 hinv7 s7 v19 v2 v21 v5 v8
  case_done hinv8 hG with h_v22 in EoCases.__eo_cmd_step_proven.case_189 using hn_v18 hn_v20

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fdivisible_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_190
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_190
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5farith_2ddivisible_2delim s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_190 using hn_v12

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_191
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2deq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_191 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5fint_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_192
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2dint_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_192 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fabs_5freal_5fgt.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_193
  store_step with ih.eo__24eo_5fprog_5farith_2dabs_2dreal_2dgt s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_193 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fgeq_5fite_5flift.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_194
  store_step with ih.eo__24eo_5fprog_5farith_2dgeq_2dite_2dlift s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_194 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fleq_5fite_5flift.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_195
  store_step with ih.eo__24eo_5fprog_5farith_2dleq_2dite_2dlift s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_195 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmin_5flt1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_196
  store_step with ih.eo__24eo_5fprog_5farith_2dmin_2dlt1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmin_5flt2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_197
  store_step with ih.eo__24eo_5fprog_5farith_2dmin_2dlt2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmax_5fgeq1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_198
  store_step with ih.eo__24eo_5fprog_5farith_2dmax_2dgeq1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_198 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earith_5fmax_5fgeq2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_199
  store_step with ih.eo__24eo_5fprog_5farith_2dmax_2dgeq2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_199 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_200
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_200 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_201
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_201
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite2 s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_201 using hn_v18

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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5foverwrite.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_202
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2doverwrite s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_202 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_203
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fread_5fover_5fwrite_5fsplit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_204
  store_step with ih.eo__24eo_5fprog_5farray_2dread_2dover_2dwrite_2dsplit s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_204 using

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
  store_step with CtorSpec.eo__24emb_5fr_2earray_5fstore_5fswap.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_205
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_205
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5farray_2dstore_2dswap s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_205 using hn_v21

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fdouble_5fnot_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_206
  store_step with ih.eo__24eo_5fprog_5fbool_2ddouble_2dnot_2delim s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_206 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_207
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_207
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_207
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dtrue s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_207 using hn_v9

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_208
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v2 h_v6 h_v7 dropping h_a3 h_v3 h_v4 hinv2 s2 v3 v4
  pat_same v7 v8 with h_v7 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_208
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v6 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v6 (by good_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_a0 h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  have hn_v9 := state_proven_nth_ne_stuck_of h_v9 (by good_tac)
  step as ⟨e_v10, he_v10⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v10 (by rw [he_v10]; rfl) h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 hinv4 e_v10 s4 v9
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dfalse s5 v2 v10 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
  case_done hinv6 hG with h_v11 in EoCases.__eo_cmd_step_proven.case_208 using hn_v9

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_209
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dtrue s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_209 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_210
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_210
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dfalse s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5feq_5fnrefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_211
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_211
  store_step with ih.eo__24eo_5fprog_5fbool_2deq_2dnrefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_211 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ffalse1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_212
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_212
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dfalse1 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_212 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ffalse2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_213
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_213
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dfalse2 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ftrue1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_214
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_214
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dtrue1 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5ftrue2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_215
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_215
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2dtrue2 s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimpl_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_216
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_216
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_216
  store_step with ih.eo__24eo_5fprog_5fbool_2dimpl_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_216 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fdual_5fimpl_5feq.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_217
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_217
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_217
  store_step with ih.eo__24eo_5fprog_5fbool_2ddual_2dimpl_2deq s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_217 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fconf.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_218
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dconf s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_218 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fconf2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_219
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dconf2 s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_219 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5ftaut.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_220
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dtaut s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_220 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5ftaut2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_221
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dtaut2 s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_221 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_222
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dde_2dmorgan s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_222 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimplies_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_223
  store_step with ih.eo__24eo_5fprog_5fbool_2dimplies_2dde_2dmorgan s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_223 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fand_5fde_5fmorgan.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_224
  store_step with ih.eo__24eo_5fprog_5fbool_2dand_2dde_2dmorgan s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_224 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5for_5fand_5fdistrib.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v15 h_v16 hinv2 s2 v15 v16
  pat_same a3 v17 with h_a3 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_225
  store_step with ih.eo__24eo_5fprog_5fbool_2dor_2dand_2ddistrib s3 v2 v5 v8 v11 v14 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v17 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v17 v2 v5 v8
  case_done hinv4 hG with h_v18 in EoCases.__eo_cmd_step_proven.case_225 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fimplies_5for_5fdistrib.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_226
  store_step with ih.eo__24eo_5fprog_5fbool_2dimplies_2dor_2ddistrib s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_226 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5frefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_227
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_227
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2drefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_227 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5fnrefl.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_228
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dnrefl s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_228 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_229
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dfalse s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_229 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a3 h_v2 h_v3 dropping h_a1 h_a2 h_v0 hinv1 s1 v0
  pat_same v3 v4 with h_v3 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a3 h_v2 dropping h_v3 h_v4 hinv2 s2 v3 v4
  pat_same a3 v5 with h_a3 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_230
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dtrue s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a3 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_cmd_step_proven.case_230 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5fcomm.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_231
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_231
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_231
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2dcomm s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_231 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fxor_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_232
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_232
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_232
  store_step with ih.eo__24eo_5fprog_5fbool_2dxor_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_232 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5fxor_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_233
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_233
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_233
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dxor_2delim s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_233 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5feq_5felim1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_234
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_234
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_234
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2deq_2delim1 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_234 using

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
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5feq_5felim2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_235
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2deq_2delim2 s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fneg_5fbranch.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_236
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v12, x_v12, h_v12⟩ ⟨v13, x_v13, h_v13⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v12 h_v13 dropping h_a3 h_v10 h_v9 hinv2 s2 v10 v9
  pat_same v13 v14 with h_v13 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_236
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v12 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v12 (by good_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_a0 h_v12 h_v13 h_v14 hinv3 s3 v12 v13 v14
  have hn_v15 := state_proven_nth_ne_stuck_of h_v15 (by good_tac)
  step as ⟨e_v16, he_v16⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v16 (by rw [he_v16]; rfl) h_v15 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  store_step with ih.eo__24eo_5fprog_5fite_2dneg_2dbranch s5 v2 v5 v8 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v16 h_v2 h_v5 h_v8 hinv5 s5 v16 v2 v5 v8
  case_done hinv6 hG with h_v17 in EoCases.__eo_cmd_step_proven.case_236 using hn_v15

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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_237
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dtrue s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_238
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dfalse s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5ffalse.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_239
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dfalse s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5ftrue.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_240
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dtrue s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_240 using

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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5flookahead_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_241
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dlookahead_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5flookahead_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_242
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dlookahead_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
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
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5flookahead_5fnot_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_243
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dlookahead_2dnot_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_243 using

theorem case_244_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_244_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_244_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5flookahead_5fnot_5fself.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_244
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_244
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_244
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_244
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_244
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dlookahead_2dnot_2dself s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_244 using

theorem case_245_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_245_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_245_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fexpand.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_245
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_245
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_245
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_245
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_245
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_245
  store_step with ih.eo__24eo_5fprog_5fite_2dexpand s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_245 using

theorem case_246_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_246_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_246_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebool_5fnot_5fite_5felim.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_246
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_246
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_246
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_246
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_246
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_246
  store_step with ih.eo__24eo_5fprog_5fbool_2dnot_2dite_2delim s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_246 using

theorem case_247_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_247_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_247_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5ftrue_5fcond.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_247
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_247
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_247
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_247
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_247
  store_step with ih.eo__24eo_5fprog_5fite_2dtrue_2dcond s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_247 using

theorem case_248_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_248_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_248_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5ffalse_5fcond.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_248
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_248
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_248
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_248
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_248
  store_step with ih.eo__24eo_5fprog_5fite_2dfalse_2dcond s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_248 using

theorem case_249_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_249_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_249_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fnot_5fcond.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_249
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_249
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_249
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_249
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_249
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_249
  store_step with ih.eo__24eo_5fprog_5fite_2dnot_2dcond s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_249 using

theorem case_250_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_250_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_250_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5feq_5fbranch.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_250
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_250
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_250
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_250
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a3 h_v2 h_v5 dropping h_v6 h_v7 hinv2 s2 v6 v7
  pat_same a3 v8 with h_a3 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_250
  store_step with ih.eo__24eo_5fprog_5fite_2deq_2dbranch s3 v2 v5 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a3 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_cmd_step_proven.case_250 using

theorem case_251_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_251_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_251_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5flookahead.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_251
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_251
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_251
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_251
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_251
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_251
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_251
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dlookahead s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_251 using

theorem case_252_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_252_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_252_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5flookahead.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_252
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_252
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_252
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_252
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_252
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_252
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_252
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dlookahead s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_252 using

theorem case_253_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_253_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_253_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5fthen_5fneg_5flookahead.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_253
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_253
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_253
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_253
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_253
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_253
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_253
  store_step with ih.eo__24eo_5fprog_5fite_2dthen_2dneg_2dlookahead s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_253 using

theorem case_254_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_254_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_254_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2eite_5felse_5fneg_5flookahead.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_254
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_254
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_254
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_254
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_254
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_254
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v11 dropping h_v12 h_v13 hinv2 s2 v12 v13
  pat_same a3 v14 with h_a3 h_v14 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_254
  store_step with ih.eo__24eo_5fprog_5fite_2delse_2dneg_2dlookahead s3 v2 v5 v8 v11 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying dropping h_a3 h_v11 h_v14 h_v2 h_v5 h_v8 hinv3 s3 v11 v14 v2 v5 v8
  case_done hinv4 hG with h_v15 in EoCases.__eo_cmd_step_proven.case_254 using

theorem case_255_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_255_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_255_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fconcat_5fextract_5fmerge.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_255
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_255
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_255
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v25 dropping h_a3 h_v21 h_v22 hinv2 s2 v21 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_255
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 dropping h_a0 h_v24 h_v25 h_v26 hinv3 s3 v24 v25 v26
  have hn_v27 := state_proven_nth_ne_stuck_of h_v27 (by good_tac)
  step as ⟨e_v28, he_v28⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v28 (by rw [he_v28]; rfl) h_v27 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 dropping h_v27 he_v28 hinv4 e_v28 s4 v27
  store_step with ih.eo__24eo_5fprog_5fbv_2dconcat_2dextract_2dmerge s5 v2 v5 v8 v11 v14 v17 v20 v28 _ _ _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v28 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v28 h_v5 h_v8 hinv5 s5 v11 v14 v17 v2 v20 v28 v5 v8
  case_done hinv6 hG with h_v29 in EoCases.__eo_cmd_step_proven.case_255 using hn_v27

theorem case_256_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_256_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_256_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fextract.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_256
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_256
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_256
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v29, s3, hinv3, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v28 dropping h_a3 h_v21 h_v22 h_v25 hinv2 s2 v21 v22 v25
  pat_same v28 v29 with h_v28 h_v29 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_256
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 dropping h_v24 h_v28 h_v29 hinv3 s3 v24 v28 v29
  have hn_v30 := state_proven_nth_ne_stuck_of h_v30 (by good_tac)
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v31 (by rw [he_v31]; rfl) h_v30 hinv4 h64 as ⟨v31, s5, hinv5, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 dropping h_v30 he_v31 hinv4 e_v31 s4 v30
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v32, s6, hinv6, h_v32⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v31 dropping h_a0 h_v27 hinv5 s5 v27
  have hn_v32 := state_proven_nth_ne_stuck_of h_v32 (by good_tac)
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v33 (by rw [he_v33]; rfl) h_v32 hinv6 h64 as ⟨v33, s7, hinv7, h_v33⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v31 dropping h_v32 he_v33 hinv6 e_v33 s6 v32
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dextract s7 v2 v5 v8 v11 v14 v17 v20 v31 v33 _ _ _ _ _ _ _ _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v31 h_v33 as ⟨v34, s8, hinv8, h_v34⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v31 h_v33 h_v5 h_v8 hinv7 s7 v11 v14 v17 v2 v20 v31 v33 v5 v8
  case_done hinv8 hG with h_v34 in EoCases.__eo_cmd_step_proven.case_256 using hn_v30 hn_v32

theorem case_257_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_257_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_257_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fwhole.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_257
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_257
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_257
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v6 dropping h_a1 h_a2 h_v0 h_v3 hinv1 s1 v0 v3
  pat_same v6 v7 with h_v6 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_257
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v9, x_v9, h_v9⟩ ⟨v10, x_v10, h_v10⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_257
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v9 h_v10 dropping h_a3 h_v6 h_v7 hinv2 s2 v6 v7
  pat_same v10 v11 with h_v10 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_257
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v9 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v9 (by good_tac) as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  have hn_v12 := state_proven_nth_ne_stuck_of h_v12 (by good_tac)
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v13 (by rw [he_v13]; rfl) h_v12 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 hinv4 e_v13 s4 v12
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dwhole s5 v2 v5 v13 _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying dropping h_v13 h_v2 h_v5 hinv5 s5 v13 v2 v5
  case_done hinv6 hG with h_v14 in EoCases.__eo_cmd_step_proven.case_257 using hn_v12

theorem case_258_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_258_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_258_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fconcat_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_258
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_258
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_258
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_258
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d1 s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_258 using hn_v21

theorem case_259_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_259_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_259_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fconcat_5f2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_259
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_259
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v31 as ⟨v33, x_v33, h_v33⟩ ⟨v34, x_v34, h_v34⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_259
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v35, s3, hinv3, h_v35⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v33 h_v34 dropping h_a3 h_v21 h_v22 h_v25 h_v28 h_v31 hinv2 s2 v21 v22 v25 v28 v31
  pat_same v34 v35 with h_v34 h_v35 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_259
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v36, s4, hinv4, h_v36⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 h_v33 dropping h_v24 h_v34 h_v35 hinv3 s3 v24 v34 v35
  have hn_v36 := state_proven_nth_ne_stuck_of h_v36 (by good_tac)
  step as ⟨e_v37, he_v37⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v37 (by rw [he_v37]; rfl) h_v36 hinv4 h64 as ⟨v37, s5, hinv5, h_v37⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 h_v33 dropping h_v36 he_v37 hinv4 e_v37 s4 v36
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v38, s6, hinv6, h_v38⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v33 h_v37 dropping h_v27 hinv5 s5 v27
  have hn_v38 := state_proven_nth_ne_stuck_of h_v38 (by good_tac)
  step as ⟨e_v39, he_v39⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v39 (by rw [he_v39]; rfl) h_v38 hinv6 h64 as ⟨v39, s7, hinv7, h_v39⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v33 h_v37 dropping h_v38 he_v39 hinv6 e_v39 s6 v38
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v40, s8, hinv8, h_v40⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v33 h_v37 h_v39 dropping h_v30 hinv7 s7 v30
  have hn_v40 := state_proven_nth_ne_stuck_of h_v40 (by good_tac)
  step as ⟨e_v41, he_v41⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v41 (by rw [he_v41]; rfl) h_v40 hinv8 h64 as ⟨v41, s9, hinv9, h_v41⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v33 h_v37 h_v39 dropping h_v40 he_v41 hinv8 e_v41 s8 v40
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v33 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v33 (by good_tac) as ⟨v42, s10, hinv10, h_v42⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v37 h_v39 h_v41 dropping h_a0 h_v33 hinv9 s9 v33
  have hn_v42 := state_proven_nth_ne_stuck_of h_v42 (by good_tac)
  step as ⟨e_v43, he_v43⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v43 (by rw [he_v43]; rfl) h_v42 hinv10 h64 as ⟨v43, s11, hinv11, h_v43⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v37 h_v39 h_v41 dropping h_v42 he_v43 hinv10 e_v43 s10 v42
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d2 s11 v2 v5 v8 v11 v14 v17 v20 v37 v39 v41 v43 _ _ _ _ _ _ _ _ _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v37 h_v39 h_v41 h_v43 as ⟨v44, s12, hinv12, h_v44⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v37 h_v39 h_v41 h_v43 h_v5 h_v8 hinv11 s11 v11 v14 v17 v2 v20 v37 v39 v41 v43 v5 v8
  case_done hinv12 hG with h_v44 in EoCases.__eo_cmd_step_proven.case_259 using hn_v36 hn_v38 hn_v40 hn_v42

theorem case_260_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_260_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_260_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fconcat_5f3.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_260
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_260
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_260
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v21 h_v22 h_v25 h_v28 hinv2 s2 v21 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_260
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
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d3 s9 v2 v5 v8 v11 v14 v17 v20 v34 v36 v38 _ _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v34 h_v36 h_v38 as ⟨v39, s10, hinv10, h_v39⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v34 h_v36 h_v38 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v20 v34 v36 v38 v5 v8
  case_done hinv10 hG with h_v39 in EoCases.__eo_cmd_step_proven.case_260 using hn_v33 hn_v35 hn_v37

theorem case_261_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_261_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_261_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fconcat_5f4.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_261
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_261
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_261
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_261
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dconcat_2d4 s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_261 using hn_v21

theorem case_262_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_262_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_262_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5feq_5fextract_5felim1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v18 as ⟨v20, x_v20, h_v20⟩ ⟨v21, x_v21, h_v21⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_262
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v22, s2, hinv2, h_v22⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v21 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v18 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v18 v3 v6 v9
  pat_same v21 v22 with h_v21 h_v22 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v31 as ⟨v33, x_v33, h_v33⟩ ⟨v34, x_v34, h_v34⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v34 as ⟨v36, x_v36, h_v36⟩ ⟨v37, x_v37, h_v37⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_262
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v38, s3, hinv3, h_v38⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v24 h_v27 h_v30 h_v33 h_v36 h_v37 dropping h_a3 h_v21 h_v22 h_v25 h_v28 h_v31 h_v34 hinv2 s2 v21 v22 v25 v28 v31 v34
  pat_same v37 v38 with h_v37 h_v38 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_262
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v24 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v39, s4, hinv4, h_v39⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 h_v33 h_v36 dropping h_v24 h_v37 h_v38 hinv3 s3 v24 v37 v38
  have hn_v39 := state_proven_nth_ne_stuck_of h_v39 (by good_tac)
  step as ⟨e_v40, he_v40⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v40 (by rw [he_v40]; rfl) h_v39 hinv4 h64 as ⟨v40, s5, hinv5, h_v40⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v27 h_v30 h_v33 h_v36 dropping h_v39 he_v40 hinv4 e_v40 s4 v39
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v27 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v41, s6, hinv6, h_v41⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v33 h_v36 h_v40 dropping h_v27 hinv5 s5 v27
  have hn_v41 := state_proven_nth_ne_stuck_of h_v41 (by good_tac)
  step as ⟨e_v42, he_v42⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v42 (by rw [he_v42]; rfl) h_v41 hinv6 h64 as ⟨v42, s7, hinv7, h_v42⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v30 h_v33 h_v36 h_v40 dropping h_v41 he_v42 hinv6 e_v42 s6 v41
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v30 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v30 (by good_tac) as ⟨v43, s8, hinv8, h_v43⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v33 h_v36 h_v40 h_v42 dropping h_v30 hinv7 s7 v30
  have hn_v43 := state_proven_nth_ne_stuck_of h_v43 (by good_tac)
  step as ⟨e_v44, he_v44⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v44 (by rw [he_v44]; rfl) h_v43 hinv8 h64 as ⟨v44, s9, hinv9, h_v44⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v33 h_v36 h_v40 h_v42 dropping h_v43 he_v44 hinv8 e_v44 s8 v43
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s9 a0 v33 _ _ hinv9 h64 (hG.rem hrem) h_a0 h_v33 (by good_tac) as ⟨v45, s10, hinv10, h_v45⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v36 h_v40 h_v42 h_v44 dropping h_v33 hinv9 s9 v33
  have hn_v45 := state_proven_nth_ne_stuck_of h_v45 (by good_tac)
  step as ⟨e_v46, he_v46⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s10 e_v46 (by rw [he_v46]; rfl) h_v45 hinv10 h64 as ⟨v46, s11, hinv11, h_v46⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v36 h_v40 h_v42 h_v44 dropping h_v45 he_v46 hinv10 e_v46 s10 v45
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s11 a0 v36 _ _ hinv11 h64 (hG.rem hrem) h_a0 h_v36 (by good_tac) as ⟨v47, s12, hinv12, h_v47⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v40 h_v42 h_v44 h_v46 dropping h_a0 h_v36 hinv11 s11 v36
  have hn_v47 := state_proven_nth_ne_stuck_of h_v47 (by good_tac)
  step as ⟨e_v48, he_v48⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s12 e_v48 (by rw [he_v48]; rfl) h_v47 hinv12 h64 as ⟨v48, s13, hinv13, h_v48⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v40 h_v42 h_v44 h_v46 dropping h_v47 he_v48 hinv12 e_v48 s12 v47
  store_step with ih.eo__24eo_5fprog_5fbv_2deq_2dextract_2delim1 s13 v2 v5 v8 v11 v14 v17 v20 v40 v42 v44 v46 v48 _ _ _ _ _ _ _ _ _ _ _ _ hinv13 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v20 h_v40 h_v42 h_v44 h_v46 h_v48 as ⟨v49, s14, hinv14, h_v49⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v20 h_v40 h_v42 h_v44 h_v46 h_v48 h_v5 h_v8 hinv13 s13 v11 v14 v17 v2 v20 v40 v42 v44 v46 v48 v5 v8
  case_done hinv14 hG with h_v49 in EoCases.__eo_cmd_step_proven.case_262 using hn_v39 hn_v41 hn_v43 hn_v45 hn_v47

theorem case_263_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_263_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_263_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5feq_5fextract_5felim2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_263
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_263
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_263
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 hinv2 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_263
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
  store_step with ih.eo__24eo_5fprog_5fbv_2deq_2dextract_2delim2 s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_263 using hn_v27 hn_v29 hn_v31

theorem case_264_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_264_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_264_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5feq_5fextract_5felim3.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_264
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v19 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_264
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_264
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v26, s3, hinv3, h_v26⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v21 h_v24 h_v25 dropping h_a3 h_v15 h_v16 h_v19 h_v22 hinv2 s2 v15 v16 v19 v22
  pat_same v25 v26 with h_v25 h_v26 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_264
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
  store_step with ih.eo__24eo_5fprog_5fbv_2deq_2dextract_2delim3 s9 v2 v5 v8 v11 v14 v28 v30 v32 _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v28 h_v30 h_v32 as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v28 h_v30 h_v32 h_v5 h_v8 hinv9 s9 v11 v14 v2 v28 v30 v32 v5 v8
  case_done hinv10 hG with h_v33 in EoCases.__eo_cmd_step_proven.case_264 using hn_v27 hn_v29 hn_v31

theorem case_265_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_265_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_265_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fnot.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_265
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_265
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_265
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_265
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_265
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_265
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dnot s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_265 using

theorem case_266_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_266_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_266_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fsign_5fextend_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_266
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_266
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_266
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_266
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_266
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v12 dropping h_a1 h_a2 h_v0 h_v3 h_v6 h_v9 hinv1 s1 v0 v3 v6 v9
  pat_same v12 v13 with h_v12 h_v13 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_266
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v15, x_v15, h_v15⟩ ⟨v16, x_v16, h_v16⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_266
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v15 h_v16 dropping h_a3 h_v12 h_v13 hinv2 s2 v12 v13
  pat_same v16 v17 with h_v16 h_v17 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_266
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v15 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v15 (by good_tac) as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_a0 h_v15 h_v16 h_v17 hinv3 s3 v15 v16 v17
  have hn_v18 := state_proven_nth_ne_stuck_of h_v18 (by good_tac)
  step as ⟨e_v19, he_v19⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v19 (by rw [he_v19]; rfl) h_v18 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 dropping h_v18 he_v19 hinv4 e_v19 s4 v18
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d1 s5 v2 v5 v8 v11 v19 _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v19 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying dropping h_v11 h_v19 h_v2 h_v5 h_v8 hinv5 s5 v11 v19 v2 v5 v8
  case_done hinv6 hG with h_v20 in EoCases.__eo_cmd_step_proven.case_266 using hn_v18

theorem case_267_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_267_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_267_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fsign_5fextend_5f2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_267
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_267
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v28 as ⟨v30, x_v30, h_v30⟩ ⟨v31, x_v31, h_v31⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_267
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v32, s3, hinv3, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v21 h_v24 h_v27 h_v30 h_v31 dropping h_a3 h_v18 h_v19 h_v22 h_v25 h_v28 hinv2 s2 v18 v19 v22 v25 v28
  pat_same v31 v32 with h_v31 h_v32 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_267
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
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d2 s11 v2 v5 v8 v11 v14 v17 v34 v36 v38 v40 _ _ _ _ _ _ _ _ _ _ hinv11 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v34 h_v36 h_v38 h_v40 as ⟨v41, s12, hinv12, h_v41⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v34 h_v36 h_v38 h_v40 h_v5 h_v8 hinv11 s11 v11 v14 v17 v2 v34 v36 v38 v40 v5 v8
  case_done hinv12 hG with h_v41 in EoCases.__eo_cmd_step_proven.case_267 using hn_v33 hn_v35 hn_v37 hn_v39

theorem case_268_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_268_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_268_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fextract_5fsign_5fextend_5f3.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v15 as ⟨v17, x_v17, h_v17⟩ ⟨v18, x_v18, h_v18⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_268
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v19, s2, hinv2, h_v19⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v18 dropping h_a1 h_a2 h_v0 h_v12 h_v15 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v15 v3 v6 v9
  pat_same v18 v19 with h_v18 h_v19 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v21, x_v21, h_v21⟩ ⟨v22, x_v22, h_v22⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v22 as ⟨v24, x_v24, h_v24⟩ ⟨v25, x_v25, h_v25⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_268
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_v25 as ⟨v27, x_v27, h_v27⟩ ⟨v28, x_v28, h_v28⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_268
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v29, s3, hinv3, h_v29⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v21 h_v24 h_v27 h_v28 dropping h_a3 h_v18 h_v19 h_v22 h_v25 hinv2 s2 v18 v19 v22 v25
  pat_same v28 v29 with h_v28 h_v29 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_268
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v21 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v21 (by good_tac) as ⟨v30, s4, hinv4, h_v30⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 h_v27 dropping h_v21 h_v28 h_v29 hinv3 s3 v21 v28 v29
  have hn_v30 := state_proven_nth_ne_stuck_of h_v30 (by good_tac)
  step as ⟨e_v31, he_v31⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v31 (by rw [he_v31]; rfl) h_v30 hinv4 h64 as ⟨v31, s5, hinv5, h_v31⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v24 h_v27 dropping h_v30 he_v31 hinv4 e_v31 s4 v30
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s5 a0 v24 _ _ hinv5 h64 (hG.rem hrem) h_a0 h_v24 (by good_tac) as ⟨v32, s6, hinv6, h_v32⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v27 h_v31 dropping h_v24 hinv5 s5 v24
  have hn_v32 := state_proven_nth_ne_stuck_of h_v32 (by good_tac)
  step as ⟨e_v33, he_v33⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s6 e_v33 (by rw [he_v33]; rfl) h_v32 hinv6 h64 as ⟨v33, s7, hinv7, h_v33⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v27 h_v31 dropping h_v32 he_v33 hinv6 e_v33 s6 v32
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s7 a0 v27 _ _ hinv7 h64 (hG.rem hrem) h_a0 h_v27 (by good_tac) as ⟨v34, s8, hinv8, h_v34⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v31 h_v33 dropping h_a0 h_v27 hinv7 s7 v27
  have hn_v34 := state_proven_nth_ne_stuck_of h_v34 (by good_tac)
  step as ⟨e_v35, he_v35⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s8 e_v35 (by rw [he_v35]; rfl) h_v34 hinv8 h64 as ⟨v35, s9, hinv9, h_v35⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v31 h_v33 dropping h_v34 he_v35 hinv8 e_v35 s8 v34
  store_step with ih.eo__24eo_5fprog_5fbv_2dextract_2dsign_2dextend_2d3 s9 v2 v5 v8 v11 v14 v17 v31 v33 v35 _ _ _ _ _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v17 h_v31 h_v33 h_v35 as ⟨v36, s10, hinv10, h_v36⟩ growing hG carrying dropping h_v11 h_v14 h_v17 h_v2 h_v31 h_v33 h_v35 h_v5 h_v8 hinv9 s9 v11 v14 v17 v2 v31 v33 v35 v5 v8
  case_done hinv10 hG with h_v36 in EoCases.__eo_cmd_step_proven.case_268 using hn_v30 hn_v32 hn_v34

theorem case_269_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_269_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_269_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fnot_5fxor.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_269
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_269
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_269
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_269
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 h_v9 dropping h_a1 h_a2 h_v0 h_v3 h_v6 hinv1 s1 v0 v3 v6
  pat_same v9 v10 with h_v9 h_v10 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_269
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_a3 h_v2 h_v5 h_v8 dropping h_v10 h_v9 hinv2 s2 v10 v9
  pat_same a3 v11 with h_a3 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_269
  store_step with ih.eo__24eo_5fprog_5fbv_2dnot_2dxor s3 v2 v5 v8 _ _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v5 h_v8 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_a3 h_v11 h_v2 h_v5 h_v8 hinv3 s3 v11 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__eo_cmd_step_proven.case_269 using

theorem case_270_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_270_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_270_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fand_5fsimplify_5f1.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_270
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_270
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_270
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_270
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d1 s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_270 using hn_v21

theorem case_271_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    case_271_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_271_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5fr_2ebv_5fand_5fsimplify_5f2.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_a2 as ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v3 as ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v6 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v9 as ⟨v11, x_v11, h_v11⟩ ⟨v12, x_v12, h_v12⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5fal_2econs.destruct h_v12 as ⟨v14, x_v14, h_v14⟩ ⟨v15, x_v15, h_v15⟩ else hinv1 hG in EoCases.__eo_cmd_step_proven.case_271
  store_step with CtorSpec.eo__24emb_5fal_2enil.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 h_a3 h_v2 h_v5 h_v8 h_v11 h_v14 h_v15 dropping h_a1 h_a2 h_v0 h_v12 h_v3 h_v6 h_v9 hinv1 s1 v0 v12 v3 v6 v9
  pat_same v15 v16 with h_v15 h_v16 using hinv2 else hinv2 hG in EoCases.__eo_cmd_step_proven.case_271
  pat_destruct CtorSpec.eo__24emb_5findl_2econs.destruct h_a3 as ⟨v18, x_v18, h_v18⟩ ⟨v19, x_v19, h_v19⟩ else hinv2 hG in EoCases.__eo_cmd_step_proven.case_271
  store_step with CtorSpec.eo__24emb_5findl_2enil.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_v2 h_v5 h_v8 h_v11 h_v14 h_v18 h_v19 dropping h_a3 h_v15 h_v16 hinv2 s2 v15 v16
  pat_same v19 v20 with h_v19 h_v20 using hinv3 else hinv3 hG in EoCases.__eo_cmd_step_proven.case_271
  store_step with ih.eo__24eo_5fstate_5fproven_5fnth s3 a0 v18 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v18 (by good_tac) as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_a0 h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  have hn_v21 := state_proven_nth_ne_stuck_of h_v21 (by good_tac)
  step as ⟨e_v22, he_v22⟩
  store_step with CtorSpec.eo__24eo_5fpf.construct s4 e_v22 (by rw [he_v22]; rfl) h_v21 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v2 h_v5 h_v8 h_v11 h_v14 dropping h_v21 he_v22 hinv4 e_v22 s4 v21
  store_step with ih.eo__24eo_5fprog_5fbv_2dand_2dsimplify_2d2 s5 v2 v5 v8 v11 v14 v22 _ _ _ _ _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v5 h_v8 h_v11 h_v14 h_v22 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v11 h_v14 h_v2 h_v22 h_v5 h_v8 hinv5 s5 v11 v14 v2 v22 v5 v8
  case_done hinv6 hG with h_v23 in EoCases.__eo_cmd_step_proven.case_271 using hn_v21

end pathos_compiled_checker
