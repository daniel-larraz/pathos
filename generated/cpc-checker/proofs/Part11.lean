module
public import $PROOFS$.Head
public import $PROOFS$.Part6
public import $PROOFS$.Part7
public import $PROOFS$.Part8
public import $PROOFS$.Part9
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

theorem cases_0_50_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_50_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_50_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_200_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_200⟩ using
  group_step with case_201_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_201⟩ using hl_200
  group_step with case_202_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_202⟩ using hl_200 hl_201
  group_step with case_203_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_200 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_201 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_202 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_203 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_203⟩ using hl_200 hl_201 hl_202
  group_none hinv4 hG with ⟨hl_200, hl_201, hl_202, hl_203⟩

theorem cases_0_51_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_51_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_51_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_204_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_204⟩ using
  group_step with case_205_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_205⟩ using hl_204
  group_step with case_206_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_206⟩ using hl_204 hl_205
  group_step with case_207_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_204 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_205 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_206 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_207 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_207⟩ using hl_204 hl_205 hl_206
  group_none hinv4 hG with ⟨hl_204, hl_205, hl_206, hl_207⟩

theorem cases_0_52_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_52_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_52_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_208_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_208⟩ using
  group_step with case_209_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_209⟩ using hl_208
  group_step with case_210_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_210⟩ using hl_208 hl_209
  group_step with case_211_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_208 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_209 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_210 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_211 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_211⟩ using hl_208 hl_209 hl_210
  group_none hinv4 hG with ⟨hl_208, hl_209, hl_210, hl_211⟩

theorem cases_0_53_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_53_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_53_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_212_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_212⟩ using
  group_step with case_213_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_213⟩ using hl_212
  group_step with case_214_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_214⟩ using hl_212 hl_213
  group_step with case_215_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_212 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_213 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_214 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_215 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_215⟩ using hl_212 hl_213 hl_214
  group_none hinv4 hG with ⟨hl_212, hl_213, hl_214, hl_215⟩

theorem cases_0_54_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_54_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_54_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_216_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_216⟩ using
  group_step with case_217_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_217⟩ using hl_216
  group_step with case_218_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_218⟩ using hl_216 hl_217
  group_step with case_219_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_216 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_217 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_218 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_219 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_219⟩ using hl_216 hl_217 hl_218
  group_none hinv4 hG with ⟨hl_216, hl_217, hl_218, hl_219⟩

theorem cases_0_55_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_55_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_55_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_220_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_220⟩ using
  group_step with case_221_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_221⟩ using hl_220
  group_step with case_222_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_222⟩ using hl_220 hl_221
  group_step with case_223_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_220 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_221 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_222 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_223 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_223⟩ using hl_220 hl_221 hl_222
  group_none hinv4 hG with ⟨hl_220, hl_221, hl_222, hl_223⟩

theorem cases_0_56_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_56_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_56_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_224_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_224⟩ using
  group_step with case_225_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_225⟩ using hl_224
  group_step with case_226_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_226⟩ using hl_224 hl_225
  group_step with case_227_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_224 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_225 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_226 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_227 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_227⟩ using hl_224 hl_225 hl_226
  group_none hinv4 hG with ⟨hl_224, hl_225, hl_226, hl_227⟩

theorem cases_0_57_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_57_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_57_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_228_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_228⟩ using
  group_step with case_229_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_229⟩ using hl_228
  group_step with case_230_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_230⟩ using hl_228 hl_229
  group_step with case_231_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_228 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_229 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_230 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_231 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_231⟩ using hl_228 hl_229 hl_230
  group_none hinv4 hG with ⟨hl_228, hl_229, hl_230, hl_231⟩

theorem cases_0_58_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_58_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_58_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_232_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_232⟩ using
  group_step with case_233_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_233⟩ using hl_232
  group_step with case_234_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_234⟩ using hl_232 hl_233
  group_step with case_235_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_232 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_233 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_234 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_235 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_235⟩ using hl_232 hl_233 hl_234
  group_none hinv4 hG with ⟨hl_232, hl_233, hl_234, hl_235⟩

theorem cases_0_59_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_59_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_59_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_236_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_236⟩ using
  group_step with case_237_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_237⟩ using hl_236
  group_step with case_238_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_238⟩ using hl_236 hl_237
  group_step with case_239_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_236 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_237 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_238 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_239 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_239⟩ using hl_236 hl_237 hl_238
  group_none hinv4 hG with ⟨hl_236, hl_237, hl_238, hl_239⟩

theorem cases_0_60_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_60_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_60_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_240_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_240⟩ using
  group_step with case_241_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_241⟩ using hl_240
  group_step with case_242_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_242⟩ using hl_240 hl_241
  group_step with case_243_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_240 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_241 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_242 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_243 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_243⟩ using hl_240 hl_241 hl_242
  group_none hinv4 hG with ⟨hl_240, hl_241, hl_242, hl_243⟩

theorem cases_0_61_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_61_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_61_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_244_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_244⟩ using
  group_step with case_245_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_245⟩ using hl_244
  group_step with case_246_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_246⟩ using hl_244 hl_245
  group_step with case_247_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_244 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_245 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_246 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_247 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_247⟩ using hl_244 hl_245 hl_246
  group_none hinv4 hG with ⟨hl_244, hl_245, hl_246, hl_247⟩

theorem cases_0_62_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_62_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_62_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_248_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_248⟩ using
  group_step with case_249_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_249⟩ using hl_248
  group_step with case_250_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_250⟩ using hl_248 hl_249
  group_step with case_251_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_248 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_249 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_250 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_251 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_251⟩ using hl_248 hl_249 hl_250
  group_none hinv4 hG with ⟨hl_248, hl_249, hl_250, hl_251⟩

theorem cases_0_63_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_63_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_63_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_252_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_252⟩ using
  group_step with case_253_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_253⟩ using hl_252
  group_step with case_254_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_254⟩ using hl_252 hl_253
  group_step with case_255_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_252 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_253 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_254 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_255 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_255⟩ using hl_252 hl_253 hl_254
  group_none hinv4 hG with ⟨hl_252, hl_253, hl_254, hl_255⟩

theorem cases_0_64_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_64_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_64_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_256_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_256⟩ using
  group_step with case_257_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_257⟩ using hl_256
  group_step with case_258_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_258⟩ using hl_256 hl_257
  group_step with case_259_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_256 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_257 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_258 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_259 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_259⟩ using hl_256 hl_257 hl_258
  group_none hinv4 hG with ⟨hl_256, hl_257, hl_258, hl_259⟩

theorem cases_0_65_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_65_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_65_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_260_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_260⟩ using
  group_step with case_261_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_261⟩ using hl_260
  group_step with case_262_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_262⟩ using hl_260 hl_261
  group_step with case_263_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_260 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_261 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_262 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_263 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_263⟩ using hl_260 hl_261 hl_262
  group_none hinv4 hG with ⟨hl_260, hl_261, hl_262, hl_263⟩

theorem cases_0_66_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_66_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_66_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_264_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_264⟩ using
  group_step with case_265_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_265⟩ using hl_264
  group_step with case_266_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_266⟩ using hl_264 hl_265
  group_step with case_267_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_264 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_265 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_266 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_267 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_267⟩ using hl_264 hl_265 hl_266
  group_none hinv4 hG with ⟨hl_264, hl_265, hl_266, hl_267⟩

theorem cases_0_67_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_67_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_67_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_268_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_268⟩ using
  group_step with case_269_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_269⟩ using hl_268
  group_step with case_270_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_270⟩ using hl_268 hl_269
  group_step with case_271_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_268 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_269 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_270 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_271 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_271⟩ using hl_268 hl_269 hl_270
  group_none hinv4 hG with ⟨hl_268, hl_269, hl_270, hl_271⟩

theorem cases_0_68_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_68_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_68_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_272_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_272⟩ using
  group_step with case_273_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_273⟩ using hl_272
  group_step with case_274_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_274⟩ using hl_272 hl_273
  group_step with case_275_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_272 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_273 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_274 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_275 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_275⟩ using hl_272 hl_273 hl_274
  group_none hinv4 hG with ⟨hl_272, hl_273, hl_274, hl_275⟩

theorem cases_0_69_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_69_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_69_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_276_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_276⟩ using
  group_step with case_277_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_277⟩ using hl_276
  group_step with case_278_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_278⟩ using hl_276 hl_277
  group_step with case_279_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_276 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_277 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_278 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_279 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_279⟩ using hl_276 hl_277 hl_278
  group_none hinv4 hG with ⟨hl_276, hl_277, hl_278, hl_279⟩

theorem cases_0_70_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_70_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_70_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_280_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_280⟩ using
  group_step with case_281_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_281⟩ using hl_280
  group_step with case_282_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_282⟩ using hl_280 hl_281
  group_step with case_283_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_280 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_281 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_282 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_283 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_283⟩ using hl_280 hl_281 hl_282
  group_none hinv4 hG with ⟨hl_280, hl_281, hl_282, hl_283⟩

theorem cases_0_71_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_71_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_71_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_284_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_284⟩ using
  group_step with case_285_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_285⟩ using hl_284
  group_step with case_286_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_286⟩ using hl_284 hl_285
  group_step with case_287_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_284 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_285 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_286 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_287 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_287⟩ using hl_284 hl_285 hl_286
  group_none hinv4 hG with ⟨hl_284, hl_285, hl_286, hl_287⟩

theorem cases_0_72_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_72_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_72_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_288_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_288⟩ using
  group_step with case_289_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_289⟩ using hl_288
  group_step with case_290_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_290⟩ using hl_288 hl_289
  group_step with case_291_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_288 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_289 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_290 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_291 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_291⟩ using hl_288 hl_289 hl_290
  group_none hinv4 hG with ⟨hl_288, hl_289, hl_290, hl_291⟩

theorem cases_0_73_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_73_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_73_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_292_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_292⟩ using
  group_step with case_293_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_293⟩ using hl_292
  group_step with case_294_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_294⟩ using hl_292 hl_293
  group_step with case_295_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_292 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_293 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_294 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_295 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_295⟩ using hl_292 hl_293 hl_294
  group_none hinv4 hG with ⟨hl_292, hl_293, hl_294, hl_295⟩

theorem cases_0_74_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_74_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_74_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_296_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_296⟩ using
  group_step with case_297_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_297⟩ using hl_296
  group_step with case_298_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_298⟩ using hl_296 hl_297
  group_step with case_299_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_296 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_297 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_298 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_299 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_299⟩ using hl_296 hl_297 hl_298
  group_none hinv4 hG with ⟨hl_296, hl_297, hl_298, hl_299⟩

theorem cases_0_75_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_75_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_75_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_300_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_300⟩ using
  group_step with case_301_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_301⟩ using hl_300
  group_step with case_302_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_302⟩ using hl_300 hl_301
  group_step with case_303_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_300 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_301 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_302 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_303 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_303⟩ using hl_300 hl_301 hl_302
  group_none hinv4 hG with ⟨hl_300, hl_301, hl_302, hl_303⟩

theorem cases_0_76_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_76_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_76_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_304_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_304⟩ using
  group_step with case_305_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_305⟩ using hl_304
  group_step with case_306_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_306⟩ using hl_304 hl_305
  group_step with case_307_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_304 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_305 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_306 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_307 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_307⟩ using hl_304 hl_305 hl_306
  group_none hinv4 hG with ⟨hl_304, hl_305, hl_306, hl_307⟩

theorem cases_0_77_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_77_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_77_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_308_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_308⟩ using
  group_step with case_309_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_309⟩ using hl_308
  group_step with case_310_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_310⟩ using hl_308 hl_309
  group_step with case_311_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_308 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_309 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_310 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_311 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_311⟩ using hl_308 hl_309 hl_310
  group_none hinv4 hG with ⟨hl_308, hl_309, hl_310, hl_311⟩

theorem cases_0_78_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_78_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_78_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_312_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_312⟩ using
  group_step with case_313_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_313⟩ using hl_312
  group_step with case_314_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_314⟩ using hl_312 hl_313
  group_step with case_315_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_312 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_313 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_314 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_315 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_315⟩ using hl_312 hl_313 hl_314
  group_none hinv4 hG with ⟨hl_312, hl_313, hl_314, hl_315⟩

theorem cases_0_79_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_79_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_79_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_316_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_316⟩ using
  group_step with case_317_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_317⟩ using hl_316
  group_step with case_318_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_318⟩ using hl_316 hl_317
  group_step with case_319_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_316 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_317 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_318 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_319 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_319⟩ using hl_316 hl_317 hl_318
  group_none hinv4 hG with ⟨hl_316, hl_317, hl_318, hl_319⟩

theorem cases_0_80_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_80_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_80_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_320_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_320⟩ using
  group_step with case_321_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_321⟩ using hl_320
  group_step with case_322_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_322⟩ using hl_320 hl_321
  group_step with case_323_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_320 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_321 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_322 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_323 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_323⟩ using hl_320 hl_321 hl_322
  group_none hinv4 hG with ⟨hl_320, hl_321, hl_322, hl_323⟩

theorem cases_0_81_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_81_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_81_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_324_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_324⟩ using
  group_step with case_325_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_325⟩ using hl_324
  group_step with case_326_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_326⟩ using hl_324 hl_325
  group_step with case_327_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_324 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_325 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_326 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_327 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_327⟩ using hl_324 hl_325 hl_326
  group_none hinv4 hG with ⟨hl_324, hl_325, hl_326, hl_327⟩

theorem cases_0_82_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_82_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_82_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_328_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_328⟩ using
  group_step with case_329_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_329⟩ using hl_328
  group_step with case_330_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_330⟩ using hl_328 hl_329
  group_step with case_331_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_328 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_329 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_330 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_331 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_331⟩ using hl_328 hl_329 hl_330
  group_none hinv4 hG with ⟨hl_328, hl_329, hl_330, hl_331⟩

theorem cases_0_83_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_83_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_83_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_332_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_332⟩ using
  group_step with case_333_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_333⟩ using hl_332
  group_step with case_334_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_334⟩ using hl_332 hl_333
  group_step with case_335_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_332 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_333 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_334 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_335 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_335⟩ using hl_332 hl_333 hl_334
  group_none hinv4 hG with ⟨hl_332, hl_333, hl_334, hl_335⟩

theorem cases_0_84_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_84_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_84_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_336_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_336⟩ using
  group_step with case_337_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_337⟩ using hl_336
  group_step with case_338_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_338⟩ using hl_336 hl_337
  group_step with case_339_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_336 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_337 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_338 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_339 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_339⟩ using hl_336 hl_337 hl_338
  group_none hinv4 hG with ⟨hl_336, hl_337, hl_338, hl_339⟩

theorem cases_0_85_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_85_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_85_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_340_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_340⟩ using
  group_step with case_341_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_341⟩ using hl_340
  group_step with case_342_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_342⟩ using hl_340 hl_341
  group_step with case_343_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_340 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_341 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_342 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_343 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_343⟩ using hl_340 hl_341 hl_342
  group_none hinv4 hG with ⟨hl_340, hl_341, hl_342, hl_343⟩

theorem cases_0_86_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_86_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_86_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_344_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_344⟩ using
  group_step with case_345_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_345⟩ using hl_344
  group_step with case_346_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_346⟩ using hl_344 hl_345
  group_step with case_347_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_344 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_345 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_346 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_347 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_347⟩ using hl_344 hl_345 hl_346
  group_none hinv4 hG with ⟨hl_344, hl_345, hl_346, hl_347⟩

theorem cases_0_87_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_87_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_87_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_348_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_348⟩ using
  group_step with case_349_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_349⟩ using hl_348
  group_step with case_350_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_350⟩ using hl_348 hl_349
  group_step with case_351_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_348 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_349 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_350 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_351 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_351⟩ using hl_348 hl_349 hl_350
  group_none hinv4 hG with ⟨hl_348, hl_349, hl_350, hl_351⟩

theorem cases_0_88_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_88_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_88_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_352_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_352⟩ using
  group_step with case_353_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_353⟩ using hl_352
  group_step with case_354_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_354⟩ using hl_352 hl_353
  group_step with case_355_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_352 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_353 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_354 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_355 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_355⟩ using hl_352 hl_353 hl_354
  group_none hinv4 hG with ⟨hl_352, hl_353, hl_354, hl_355⟩

theorem cases_0_89_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_89_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_89_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_356_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_356⟩ using
  group_step with case_357_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_357⟩ using hl_356
  group_step with case_358_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_358⟩ using hl_356 hl_357
  group_step with case_359_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_356 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_357 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_358 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_359 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_359⟩ using hl_356 hl_357 hl_358
  group_none hinv4 hG with ⟨hl_356, hl_357, hl_358, hl_359⟩

theorem cases_0_90_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_90_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_90_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_360_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_360⟩ using
  group_step with case_361_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_361⟩ using hl_360
  group_step with case_362_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_362⟩ using hl_360 hl_361
  group_step with case_363_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_360 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_361 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_362 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_363 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_363⟩ using hl_360 hl_361 hl_362
  group_none hinv4 hG with ⟨hl_360, hl_361, hl_362, hl_363⟩

theorem cases_0_91_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_91_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_91_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_364_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_364⟩ using
  group_step with case_365_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_365⟩ using hl_364
  group_step with case_366_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_366⟩ using hl_364 hl_365
  group_step with case_367_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_364 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_365 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_366 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_367 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_367⟩ using hl_364 hl_365 hl_366
  group_none hinv4 hG with ⟨hl_364, hl_365, hl_366, hl_367⟩

theorem cases_0_92_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_92_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_92_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_368_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_368⟩ using
  group_step with case_369_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_369⟩ using hl_368
  group_step with case_370_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_370⟩ using hl_368 hl_369
  group_step with case_371_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_368 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_369 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_370 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_371 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_371⟩ using hl_368 hl_369 hl_370
  group_none hinv4 hG with ⟨hl_368, hl_369, hl_370, hl_371⟩

theorem cases_0_93_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_93_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_93_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_372_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_372⟩ using
  group_step with case_373_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_373⟩ using hl_372
  group_step with case_374_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_374⟩ using hl_372 hl_373
  group_step with case_375_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_372 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_373 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_374 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_375 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_375⟩ using hl_372 hl_373 hl_374
  group_none hinv4 hG with ⟨hl_372, hl_373, hl_374, hl_375⟩

theorem cases_0_94_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_94_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_94_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_376_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_376⟩ using
  group_step with case_377_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_377⟩ using hl_376
  group_step with case_378_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_378⟩ using hl_376 hl_377
  group_step with case_379_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_376 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_377 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_378 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_379 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_379⟩ using hl_376 hl_377 hl_378
  group_none hinv4 hG with ⟨hl_376, hl_377, hl_378, hl_379⟩

theorem cases_0_95_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_95_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_95_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_380_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_380⟩ using
  group_step with case_381_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_381⟩ using hl_380
  group_step with case_382_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_382⟩ using hl_380 hl_381
  group_step with case_383_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_380 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_381 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_382 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_383 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_383⟩ using hl_380 hl_381 hl_382
  group_none hinv4 hG with ⟨hl_380, hl_381, hl_382, hl_383⟩

theorem cases_0_96_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_96_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_96_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_384_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_384⟩ using
  group_step with case_385_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_385⟩ using hl_384
  group_step with case_386_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_386⟩ using hl_384 hl_385
  group_step with case_387_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_384 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_385 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_386 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_387 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_387⟩ using hl_384 hl_385 hl_386
  group_none hinv4 hG with ⟨hl_384, hl_385, hl_386, hl_387⟩

theorem cases_0_97_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_97_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_97_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_388_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_388⟩ using
  group_step with case_389_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_389⟩ using hl_388
  group_step with case_390_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_390⟩ using hl_388 hl_389
  group_step with case_391_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_388 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_389 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_390 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_391 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_391⟩ using hl_388 hl_389 hl_390
  group_none hinv4 hG with ⟨hl_388, hl_389, hl_390, hl_391⟩

theorem cases_0_98_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_98_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_98_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_392_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_392⟩ using
  group_step with case_393_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_393⟩ using hl_392
  group_step with case_394_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_394⟩ using hl_392 hl_393
  group_step with case_395_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_392 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_393 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_394 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_395 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_395⟩ using hl_392 hl_393 hl_394
  group_none hinv4 hG with ⟨hl_392, hl_393, hl_394, hl_395⟩

theorem cases_0_99_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_99_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_99_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_396_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_396⟩ using
  group_step with case_397_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_397⟩ using hl_396
  group_step with case_398_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_398⟩ using hl_396 hl_397
  group_step with case_399_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_396 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_397 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_398 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_399 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_399⟩ using hl_396 hl_397 hl_398
  group_none hinv4 hG with ⟨hl_396, hl_397, hl_398, hl_399⟩

theorem cases_0_100_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_100_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_100_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_400_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_400⟩ using
  group_step with case_401_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_401⟩ using hl_400
  group_step with case_402_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_402⟩ using hl_400 hl_401
  group_step with case_403_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_400 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_401 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_402 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_403 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_403⟩ using hl_400 hl_401 hl_402
  group_none hinv4 hG with ⟨hl_400, hl_401, hl_402, hl_403⟩

theorem cases_0_101_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_101_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_101_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_404_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_404⟩ using
  group_step with case_405_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_405⟩ using hl_404
  group_step with case_406_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_406⟩ using hl_404 hl_405
  group_step with case_407_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_404 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_405 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_406 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_407 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_407⟩ using hl_404 hl_405 hl_406
  group_none hinv4 hG with ⟨hl_404, hl_405, hl_406, hl_407⟩

theorem cases_0_102_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_102_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_102_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_408_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_408⟩ using
  group_step with case_409_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_409⟩ using hl_408
  group_step with case_410_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_410⟩ using hl_408 hl_409
  group_step with case_411_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_408 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_409 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_410 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_411 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_411⟩ using hl_408 hl_409 hl_410
  group_none hinv4 hG with ⟨hl_408, hl_409, hl_410, hl_411⟩

theorem cases_0_103_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_103_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_103_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_412_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_412⟩ using
  group_step with case_413_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_413⟩ using hl_412
  group_step with case_414_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_414⟩ using hl_412 hl_413
  group_step with case_415_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_412 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_413 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_414 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_415 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_415⟩ using hl_412 hl_413 hl_414
  group_none hinv4 hG with ⟨hl_412, hl_413, hl_414, hl_415⟩

theorem cases_0_104_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_104_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_104_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_416_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_416⟩ using
  group_step with case_417_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_417⟩ using hl_416
  group_step with case_418_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_418⟩ using hl_416 hl_417
  group_step with case_419_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_416 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_417 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_418 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_419 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_419⟩ using hl_416 hl_417 hl_418
  group_none hinv4 hG with ⟨hl_416, hl_417, hl_418, hl_419⟩

theorem cases_0_105_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_105_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_105_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_420_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_420⟩ using
  group_step with case_421_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_421⟩ using hl_420
  group_step with case_422_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_422⟩ using hl_420 hl_421
  group_step with case_423_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_420 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_421 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_422 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_423 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_423⟩ using hl_420 hl_421 hl_422
  group_none hinv4 hG with ⟨hl_420, hl_421, hl_422, hl_423⟩

theorem cases_0_106_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_106_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_106_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_424_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_424⟩ using
  group_step with case_425_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_425⟩ using hl_424
  group_step with case_426_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_426⟩ using hl_424 hl_425
  group_step with case_427_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_424 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_425 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_426 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_427 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_427⟩ using hl_424 hl_425 hl_426
  group_none hinv4 hG with ⟨hl_424, hl_425, hl_426, hl_427⟩

theorem cases_0_107_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_107_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_107_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_428_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_428⟩ using
  group_step with case_429_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_429⟩ using hl_428
  group_step with case_430_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_430⟩ using hl_428 hl_429
  group_step with case_431_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_428 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_429 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_430 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_431 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_431⟩ using hl_428 hl_429 hl_430
  group_none hinv4 hG with ⟨hl_428, hl_429, hl_430, hl_431⟩

theorem cases_0_108_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_108_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_108_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_432_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_432⟩ using
  group_step with case_433_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_433⟩ using hl_432
  group_step with case_434_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_434⟩ using hl_432 hl_433
  group_step with case_435_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_432 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_433 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_434 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_435 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_435⟩ using hl_432 hl_433 hl_434
  group_none hinv4 hG with ⟨hl_432, hl_433, hl_434, hl_435⟩

theorem cases_0_109_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_109_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_109_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_436_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_436⟩ using
  group_step with case_437_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_437⟩ using hl_436
  group_step with case_438_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_438⟩ using hl_436 hl_437
  group_step with case_439_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_436 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_437 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_438 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_439 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_439⟩ using hl_436 hl_437 hl_438
  group_none hinv4 hG with ⟨hl_436, hl_437, hl_438, hl_439⟩

theorem cases_0_110_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_110_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_110_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_440_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_440⟩ using
  group_step with case_441_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_441⟩ using hl_440
  group_step with case_442_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_442⟩ using hl_440 hl_441
  group_step with case_443_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_440 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_441 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_442 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_443 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_443⟩ using hl_440 hl_441 hl_442
  group_none hinv4 hG with ⟨hl_440, hl_441, hl_442, hl_443⟩

theorem cases_0_111_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_111_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_111_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_444_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_444⟩ using
  group_step with case_445_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_445⟩ using hl_444
  group_step with case_446_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_446⟩ using hl_444 hl_445
  group_step with case_447_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_444 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_445 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_446 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_447 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_447⟩ using hl_444 hl_445 hl_446
  group_none hinv4 hG with ⟨hl_444, hl_445, hl_446, hl_447⟩

theorem cases_0_112_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_112_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_112_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_448_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_448⟩ using
  group_step with case_449_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_449⟩ using hl_448
  group_step with case_450_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_450⟩ using hl_448 hl_449
  group_step with case_451_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_448 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_449 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_450 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_451 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_451⟩ using hl_448 hl_449 hl_450
  group_none hinv4 hG with ⟨hl_448, hl_449, hl_450, hl_451⟩

theorem cases_0_113_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_113_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_113_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_452_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_452⟩ using
  group_step with case_453_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_453⟩ using hl_452
  group_step with case_454_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_454⟩ using hl_452 hl_453
  group_step with case_455_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_452 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_453 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_454 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_455 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_455⟩ using hl_452 hl_453 hl_454
  group_none hinv4 hG with ⟨hl_452, hl_453, hl_454, hl_455⟩

theorem cases_0_114_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_114_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_114_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_456_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_456⟩ using
  group_step with case_457_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_457⟩ using hl_456
  group_step with case_458_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_458⟩ using hl_456 hl_457
  group_step with case_459_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_456 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_457 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_458 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_459 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_459⟩ using hl_456 hl_457 hl_458
  group_none hinv4 hG with ⟨hl_456, hl_457, hl_458, hl_459⟩

theorem cases_0_115_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_115_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_115_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_460_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_460⟩ using
  group_step with case_461_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_461⟩ using hl_460
  group_step with case_462_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_462⟩ using hl_460 hl_461
  group_step with case_463_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_460 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_461 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_462 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_463 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_463⟩ using hl_460 hl_461 hl_462
  group_none hinv4 hG with ⟨hl_460, hl_461, hl_462, hl_463⟩

theorem cases_0_116_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_116_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_116_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_464_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_464⟩ using
  group_step with case_465_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_465⟩ using hl_464
  group_step with case_466_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_466⟩ using hl_464 hl_465
  group_step with case_467_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_464 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_465 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_466 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_467 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_467⟩ using hl_464 hl_465 hl_466
  group_none hinv4 hG with ⟨hl_464, hl_465, hl_466, hl_467⟩

theorem cases_0_117_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_117_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_117_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_468_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_468⟩ using
  group_step with case_469_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_469⟩ using hl_468
  group_step with case_470_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_470⟩ using hl_468 hl_469
  group_step with case_471_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_468 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_469 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_470 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_471 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_471⟩ using hl_468 hl_469 hl_470
  group_none hinv4 hG with ⟨hl_468, hl_469, hl_470, hl_471⟩

theorem cases_0_118_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_118_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_118_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_472_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_472⟩ using
  group_step with case_473_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_473⟩ using hl_472
  group_step with case_474_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_474⟩ using hl_472 hl_473
  group_step with case_475_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_472 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_473 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_474 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_475 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_475⟩ using hl_472 hl_473 hl_474
  group_none hinv4 hG with ⟨hl_472, hl_473, hl_474, hl_475⟩

theorem cases_0_119_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_119_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_119_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_476_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_476⟩ using
  group_step with case_477_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_477⟩ using hl_476
  group_step with case_478_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_478⟩ using hl_476 hl_477
  group_step with case_479_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_476 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_477 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_478 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_479 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_479⟩ using hl_476 hl_477 hl_478
  group_none hinv4 hG with ⟨hl_476, hl_477, hl_478, hl_479⟩

theorem cases_0_120_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_120_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_120_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_480_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_480⟩ using
  group_step with case_481_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_481⟩ using hl_480
  group_step with case_482_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_482⟩ using hl_480 hl_481
  group_step with case_483_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_480 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_481 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_482 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_483 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_483⟩ using hl_480 hl_481 hl_482
  group_none hinv4 hG with ⟨hl_480, hl_481, hl_482, hl_483⟩

theorem cases_0_121_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_121_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_121_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_484_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_484⟩ using
  group_step with case_485_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_485⟩ using hl_484
  group_step with case_486_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_486⟩ using hl_484 hl_485
  group_step with case_487_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_484 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_485 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_486 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_487 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_487⟩ using hl_484 hl_485 hl_486
  group_none hinv4 hG with ⟨hl_484, hl_485, hl_486, hl_487⟩

theorem cases_0_122_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_122_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_122_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_488_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_488⟩ using
  group_step with case_489_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_489⟩ using hl_488
  group_step with case_490_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_490⟩ using hl_488 hl_489
  group_step with case_491_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_488 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_489 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_490 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_491 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_491⟩ using hl_488 hl_489 hl_490
  group_none hinv4 hG with ⟨hl_488, hl_489, hl_490, hl_491⟩

theorem cases_0_123_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_123_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_123_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_492_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_492⟩ using
  group_step with case_493_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_493⟩ using hl_492
  group_step with case_494_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_494⟩ using hl_492 hl_493
  group_step with case_495_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_492 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_493 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_494 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_495 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_495⟩ using hl_492 hl_493 hl_494
  group_none hinv4 hG with ⟨hl_492, hl_493, hl_494, hl_495⟩

theorem cases_0_124_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_124_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_124_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_496_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_496⟩ using
  group_step with case_497_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_497⟩ using hl_496
  group_step with case_498_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_498⟩ using hl_496 hl_497
  group_step with case_499_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_496 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_497 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_498 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_499 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_499⟩ using hl_496 hl_497 hl_498
  group_none hinv4 hG with ⟨hl_496, hl_497, hl_498, hl_499⟩

theorem cases_0_125_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_125_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_125_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_500_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_500⟩ using
  group_step with case_501_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_501⟩ using hl_500
  group_step with case_502_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_502⟩ using hl_500 hl_501
  group_step with case_503_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_500 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_501 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_502 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_503 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_503⟩ using hl_500 hl_501 hl_502
  group_none hinv4 hG with ⟨hl_500, hl_501, hl_502, hl_503⟩

theorem cases_0_126_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_126_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_126_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_504_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_504⟩ using
  group_step with case_505_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_505⟩ using hl_504
  group_step with case_506_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_506⟩ using hl_504 hl_505
  group_step with case_507_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_504 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_505 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_506 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_507 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_507⟩ using hl_504 hl_505 hl_506
  group_none hinv4 hG with ⟨hl_504, hl_505, hl_506, hl_507⟩

theorem cases_0_127_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_127_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_127_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_508_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_508⟩ using
  group_step with case_509_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_509⟩ using hl_508
  group_step with case_510_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_510⟩ using hl_508 hl_509
  group_step with case_511_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_508 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_509 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_510 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_511 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_511⟩ using hl_508 hl_509 hl_510
  group_none hinv4 hG with ⟨hl_508, hl_509, hl_510, hl_511⟩

end pathos_compiled_checker
