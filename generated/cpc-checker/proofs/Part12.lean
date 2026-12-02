module
public import $PROOFS$.Head
public import $PROOFS$.Part11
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

theorem cases_0_128_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_128_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_128_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_512_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_512⟩ using
  group_step with case_513_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_513⟩ using hl_512
  group_step with case_514_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_514⟩ using hl_512 hl_513
  group_step with case_515_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_512 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_513 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_514 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_515 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_515⟩ using hl_512 hl_513 hl_514
  group_none hinv4 hG with ⟨hl_512, hl_513, hl_514, hl_515⟩

theorem cases_0_129_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_129_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_129_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_516_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_516⟩ using
  group_step with case_517_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_517⟩ using hl_516
  group_step with case_518_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_518⟩ using hl_516 hl_517
  group_step with case_519_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_516 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_517 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_518 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_519 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_519⟩ using hl_516 hl_517 hl_518
  group_none hinv4 hG with ⟨hl_516, hl_517, hl_518, hl_519⟩

theorem cases_0_130_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_130_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_130_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_520_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_520⟩ using
  group_step with case_521_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_521⟩ using hl_520
  group_step with case_522_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_522⟩ using hl_520 hl_521
  group_step with case_523_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_520 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_521 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_522 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_523 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_523⟩ using hl_520 hl_521 hl_522
  group_none hinv4 hG with ⟨hl_520, hl_521, hl_522, hl_523⟩

theorem cases_0_131_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_131_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_131_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_524_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_524⟩ using
  group_step with case_525_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_525⟩ using hl_524
  group_step with case_526_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_526⟩ using hl_524 hl_525
  group_step with case_527_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_524 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_525 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_526 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_527 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_527⟩ using hl_524 hl_525 hl_526
  group_none hinv4 hG with ⟨hl_524, hl_525, hl_526, hl_527⟩

theorem cases_0_132_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_132_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_132_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_528_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_528⟩ using
  group_step with case_529_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_529⟩ using hl_528
  group_step with case_530_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_530⟩ using hl_528 hl_529
  group_step with case_531_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_528 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_529 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_530 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_531 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_531⟩ using hl_528 hl_529 hl_530
  group_none hinv4 hG with ⟨hl_528, hl_529, hl_530, hl_531⟩

theorem cases_0_133_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_133_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_133_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_532_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_532⟩ using
  group_step with case_533_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_533⟩ using hl_532
  group_step with case_534_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_534⟩ using hl_532 hl_533
  group_step with case_535_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_532 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_533 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_534 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_535 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_535⟩ using hl_532 hl_533 hl_534
  group_none hinv4 hG with ⟨hl_532, hl_533, hl_534, hl_535⟩

theorem cases_0_134_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_134_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_134_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_536_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_536⟩ using
  group_step with case_537_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_537⟩ using hl_536
  group_step with case_538_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_538⟩ using hl_536 hl_537
  group_step with case_539_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_536 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_537 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_538 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_539 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_539⟩ using hl_536 hl_537 hl_538
  group_none hinv4 hG with ⟨hl_536, hl_537, hl_538, hl_539⟩

theorem cases_0_135_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_135_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_135_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_540_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_540⟩ using
  group_step with case_541_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_541⟩ using hl_540
  group_step with case_542_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_542⟩ using hl_540 hl_541
  group_step with case_543_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_540 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_541 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_542 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_543 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_543⟩ using hl_540 hl_541 hl_542
  group_none hinv4 hG with ⟨hl_540, hl_541, hl_542, hl_543⟩

theorem cases_0_136_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_136_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_136_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_544_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_544⟩ using
  group_step with case_545_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_545⟩ using hl_544
  group_step with case_546_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_546⟩ using hl_544 hl_545
  group_step with case_547_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_544 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_545 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_546 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_547 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_547⟩ using hl_544 hl_545 hl_546
  group_none hinv4 hG with ⟨hl_544, hl_545, hl_546, hl_547⟩

theorem cases_0_137_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_137_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_137_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_548_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_548⟩ using
  group_step with case_549_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_549⟩ using hl_548
  group_step with case_550_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_550⟩ using hl_548 hl_549
  group_step with case_551_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_548 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_549 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_550 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_551 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_551⟩ using hl_548 hl_549 hl_550
  group_none hinv4 hG with ⟨hl_548, hl_549, hl_550, hl_551⟩

theorem cases_0_138_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_138_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_138_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_552_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_552⟩ using
  group_step with case_553_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_553⟩ using hl_552
  group_step with case_554_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_554⟩ using hl_552 hl_553
  group_step with case_555_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_552 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_553 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_554 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_555 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_555⟩ using hl_552 hl_553 hl_554
  group_none hinv4 hG with ⟨hl_552, hl_553, hl_554, hl_555⟩

theorem cases_0_139_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_139_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_139_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_556_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_556⟩ using
  group_step with case_557_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_557⟩ using hl_556
  group_step with case_558_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_558⟩ using hl_556 hl_557
  group_step with case_559_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_556 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_557 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_558 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_559 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_559⟩ using hl_556 hl_557 hl_558
  group_none hinv4 hG with ⟨hl_556, hl_557, hl_558, hl_559⟩

theorem cases_0_140_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_140_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_140_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_560_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_560⟩ using
  group_step with case_561_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_561⟩ using hl_560
  group_step with case_562_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_562⟩ using hl_560 hl_561
  group_step with case_563_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_560 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_561 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_562 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_563 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_563⟩ using hl_560 hl_561 hl_562
  group_none hinv4 hG with ⟨hl_560, hl_561, hl_562, hl_563⟩

theorem cases_0_141_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_141_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_141_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_564_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_564⟩ using
  group_step with case_565_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_565⟩ using hl_564
  group_step with case_566_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_566⟩ using hl_564 hl_565
  group_step with case_567_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_564 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_565 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_566 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_567 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_567⟩ using hl_564 hl_565 hl_566
  group_none hinv4 hG with ⟨hl_564, hl_565, hl_566, hl_567⟩

theorem cases_0_142_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_142_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_142_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_568_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_568⟩ using
  group_step with case_569_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_569⟩ using hl_568
  group_step with case_570_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_570⟩ using hl_568 hl_569
  group_step with case_571_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_568 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_569 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_570 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_571 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_571⟩ using hl_568 hl_569 hl_570
  group_none hinv4 hG with ⟨hl_568, hl_569, hl_570, hl_571⟩

theorem cases_0_143_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_143_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_143_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_572_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_572⟩ using
  group_step with case_573_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_573⟩ using hl_572
  group_step with case_574_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_574⟩ using hl_572 hl_573
  group_step with case_575_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_572 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_573 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_574 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_575 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_575⟩ using hl_572 hl_573 hl_574
  group_none hinv4 hG with ⟨hl_572, hl_573, hl_574, hl_575⟩

theorem cases_0_144_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_144_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_144_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_576_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_576⟩ using
  group_step with case_577_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_577⟩ using hl_576
  group_step with case_578_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_578⟩ using hl_576 hl_577
  group_step with case_579_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_576 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_577 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_578 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_579 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_579⟩ using hl_576 hl_577 hl_578
  group_none hinv4 hG with ⟨hl_576, hl_577, hl_578, hl_579⟩

theorem cases_0_145_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_145_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_145_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_580_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_580⟩ using
  group_step with case_581_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_581⟩ using hl_580
  group_step with case_582_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_582⟩ using hl_580 hl_581
  group_step with case_583_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_580 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_581 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_582 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_583 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_583⟩ using hl_580 hl_581 hl_582
  group_none hinv4 hG with ⟨hl_580, hl_581, hl_582, hl_583⟩

theorem cases_0_146_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_146_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_146_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_584_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_584⟩ using
  group_step with case_585_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_585⟩ using hl_584
  group_step with case_586_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_586⟩ using hl_584 hl_585
  group_step with case_587_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_584 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_585 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_586 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_587 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_587⟩ using hl_584 hl_585 hl_586
  group_none hinv4 hG with ⟨hl_584, hl_585, hl_586, hl_587⟩

theorem cases_0_147_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_147_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_147_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_588_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_588⟩ using
  group_step with case_589_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_589⟩ using hl_588
  group_step with case_590_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_590⟩ using hl_588 hl_589
  group_step with case_591_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_588 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_589 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_590 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_591 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_591⟩ using hl_588 hl_589 hl_590
  group_none hinv4 hG with ⟨hl_588, hl_589, hl_590, hl_591⟩

theorem cases_0_148_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_148_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_148_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_592_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_592⟩ using
  group_step with case_593_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_593⟩ using hl_592
  group_step with case_594_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_594⟩ using hl_592 hl_593
  group_step with case_595_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_592 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_593 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_594 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_595 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_595⟩ using hl_592 hl_593 hl_594
  group_none hinv4 hG with ⟨hl_592, hl_593, hl_594, hl_595⟩

theorem cases_0_149_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_149_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_149_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_596_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_596⟩ using
  group_step with case_597_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_597⟩ using hl_596
  group_step with case_598_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_598⟩ using hl_596 hl_597
  group_step with case_599_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_596 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_597 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_598 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_599 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_599⟩ using hl_596 hl_597 hl_598
  group_none hinv4 hG with ⟨hl_596, hl_597, hl_598, hl_599⟩

theorem cases_0_150_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_150_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_150_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_600_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_600⟩ using
  group_step with case_601_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_601⟩ using hl_600
  group_step with case_602_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_602⟩ using hl_600 hl_601
  group_step with case_603_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_600 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_601 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_602 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_603 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_603⟩ using hl_600 hl_601 hl_602
  group_none hinv4 hG with ⟨hl_600, hl_601, hl_602, hl_603⟩

theorem cases_0_151_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_151_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_151_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_604_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_604⟩ using
  group_step with case_605_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_605⟩ using hl_604
  group_step with case_606_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_606⟩ using hl_604 hl_605
  group_step with case_607_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_604 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_605 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_606 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_607 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_607⟩ using hl_604 hl_605 hl_606
  group_none hinv4 hG with ⟨hl_604, hl_605, hl_606, hl_607⟩

theorem cases_0_152_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_152_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_152_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_608_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_608⟩ using
  group_step with case_609_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_609⟩ using hl_608
  group_step with case_610_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_610⟩ using hl_608 hl_609
  group_step with case_611_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_608 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_609 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_610 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_611 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_611⟩ using hl_608 hl_609 hl_610
  group_none hinv4 hG with ⟨hl_608, hl_609, hl_610, hl_611⟩

theorem cases_0_153_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_153_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_153_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_612_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_612⟩ using
  group_step with case_613_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_613⟩ using hl_612
  group_step with case_614_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_612 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_613 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_614 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_614⟩ using hl_612 hl_613
  group_none hinv3 hG with ⟨hl_612, hl_613, hl_614⟩

theorem cases_1_0_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_0_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_0_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_0_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using
  group_step with cases_0_1_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_4, hl_5, hl_6, hl_7⟩ using hl_0 hl_1 hl_2 hl_3
  group_step with cases_0_2_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  group_step with cases_0_3_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_0 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_1 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_2 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_3 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_4 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_5 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_6 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_7 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_8 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_9 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_10 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_11 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_12 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_13 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_14 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_15 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_12, hl_13, hl_14, hl_15⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7, hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_1_1_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_1_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_1_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_4_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_16, hl_17, hl_18, hl_19⟩ using
  group_step with cases_0_5_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_20, hl_21, hl_22, hl_23⟩ using hl_16 hl_17 hl_18 hl_19
  group_step with cases_0_6_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_24, hl_25, hl_26, hl_27⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23
  group_step with cases_0_7_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_16 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_17 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_18 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_19 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_20 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_21 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_22 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_23 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_24 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_25 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_26 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_27 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_28 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_29 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_30 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_31 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_28, hl_29, hl_30, hl_31⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22 hl_23 hl_24 hl_25 hl_26 hl_27
  group_none hinv4 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23, hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

theorem cases_1_2_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_2_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_2_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_8_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_32, hl_33, hl_34, hl_35⟩ using
  group_step with cases_0_9_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_36, hl_37, hl_38, hl_39⟩ using hl_32 hl_33 hl_34 hl_35
  group_step with cases_0_10_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_40, hl_41, hl_42, hl_43⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39
  group_step with cases_0_11_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_32 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_33 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_34 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_35 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_36 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_37 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_38 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_39 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_40 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_41 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_42 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_43 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_44 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_45 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_46 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_47 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_44, hl_45, hl_46, hl_47⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38 hl_39 hl_40 hl_41 hl_42 hl_43
  group_none hinv4 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39, hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

theorem cases_1_3_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_3_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_3_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_12_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_48, hl_49, hl_50, hl_51⟩ using
  group_step with cases_0_13_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_52, hl_53, hl_54, hl_55⟩ using hl_48 hl_49 hl_50 hl_51
  group_step with cases_0_14_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_56, hl_57, hl_58, hl_59⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55
  group_step with cases_0_15_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_48 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_49 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_50 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_51 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_52 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_53 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_54 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_55 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_56 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_57 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_58 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_59 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_60 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_61 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_62 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_63 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_60, hl_61, hl_62, hl_63⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54 hl_55 hl_56 hl_57 hl_58 hl_59
  group_none hinv4 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55, hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_1_4_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_4_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_4_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_16_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_64, hl_65, hl_66, hl_67⟩ using
  group_step with cases_0_17_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_68, hl_69, hl_70, hl_71⟩ using hl_64 hl_65 hl_66 hl_67
  group_step with cases_0_18_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_72, hl_73, hl_74, hl_75⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70 hl_71
  group_step with cases_0_19_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_64 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_65 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_66 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_67 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_68 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_69 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_70 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_71 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_72 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_73 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_74 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_75 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_76 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_77 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_78 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_79 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_76, hl_77, hl_78, hl_79⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70 hl_71 hl_72 hl_73 hl_74 hl_75
  group_none hinv4 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71, hl_72, hl_73, hl_74, hl_75, hl_76, hl_77, hl_78, hl_79⟩

theorem cases_1_5_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_5_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_5_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_20_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_80, hl_81, hl_82, hl_83⟩ using
  group_step with cases_0_21_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_84, hl_85, hl_86, hl_87⟩ using hl_80 hl_81 hl_82 hl_83
  group_step with cases_0_22_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_88, hl_89, hl_90, hl_91⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85 hl_86 hl_87
  group_step with cases_0_23_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_80 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_81 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_82 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_83 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_84 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_85 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_86 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_87 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_88 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_89 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_90 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_91 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_92 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_93 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_94 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_95 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_92, hl_93, hl_94, hl_95⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85 hl_86 hl_87 hl_88 hl_89 hl_90 hl_91
  group_none hinv4 hG with ⟨hl_80, hl_81, hl_82, hl_83, hl_84, hl_85, hl_86, hl_87, hl_88, hl_89, hl_90, hl_91, hl_92, hl_93, hl_94, hl_95⟩

theorem cases_1_6_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_6_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_6_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_24_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_96, hl_97, hl_98, hl_99⟩ using
  group_step with cases_0_25_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_100, hl_101, hl_102, hl_103⟩ using hl_96 hl_97 hl_98 hl_99
  group_step with cases_0_26_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_104, hl_105, hl_106, hl_107⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101 hl_102 hl_103
  group_step with cases_0_27_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_96 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_97 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_98 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_99 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_108, hl_109, hl_110, hl_111⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101 hl_102 hl_103 hl_104 hl_105 hl_106 hl_107
  group_none hinv4 hG with ⟨hl_96, hl_97, hl_98, hl_99, hl_100, hl_101, hl_102, hl_103, hl_104, hl_105, hl_106, hl_107, hl_108, hl_109, hl_110, hl_111⟩

theorem cases_1_7_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_7_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_7_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_28_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_112, hl_113, hl_114, hl_115⟩ using
  group_step with cases_0_29_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_116, hl_117, hl_118, hl_119⟩ using hl_112 hl_113 hl_114 hl_115
  group_step with cases_0_30_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_120, hl_121, hl_122, hl_123⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117 hl_118 hl_119
  group_step with cases_0_31_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_124, hl_125, hl_126, hl_127⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117 hl_118 hl_119 hl_120 hl_121 hl_122 hl_123
  group_none hinv4 hG with ⟨hl_112, hl_113, hl_114, hl_115, hl_116, hl_117, hl_118, hl_119, hl_120, hl_121, hl_122, hl_123, hl_124, hl_125, hl_126, hl_127⟩

theorem cases_1_8_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_8_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_8_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_32_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_128, hl_129, hl_130, hl_131⟩ using
  group_step with cases_0_33_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_132, hl_133, hl_134, hl_135⟩ using hl_128 hl_129 hl_130 hl_131
  group_step with cases_0_34_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_136, hl_137, hl_138, hl_139⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133 hl_134 hl_135
  group_step with cases_0_35_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_140, hl_141, hl_142, hl_143⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133 hl_134 hl_135 hl_136 hl_137 hl_138 hl_139
  group_none hinv4 hG with ⟨hl_128, hl_129, hl_130, hl_131, hl_132, hl_133, hl_134, hl_135, hl_136, hl_137, hl_138, hl_139, hl_140, hl_141, hl_142, hl_143⟩

theorem cases_1_9_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_1_9_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_1_9_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with cases_0_36_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_144, hl_145, hl_146, hl_147⟩ using
  group_step with cases_0_37_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_148, hl_149, hl_150, hl_151⟩ using hl_144 hl_145 hl_146 hl_147
  group_step with cases_0_38_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_152, hl_153, hl_154, hl_155⟩ using hl_144 hl_145 hl_146 hl_147 hl_148 hl_149 hl_150 hl_151
  group_step with cases_0_39_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_156, hl_157, hl_158, hl_159⟩ using hl_144 hl_145 hl_146 hl_147 hl_148 hl_149 hl_150 hl_151 hl_152 hl_153 hl_154 hl_155
  group_none hinv4 hG with ⟨hl_144, hl_145, hl_146, hl_147, hl_148, hl_149, hl_150, hl_151, hl_152, hl_153, hl_154, hl_155, hl_156, hl_157, hl_158, hl_159⟩

end pathos_compiled_checker
