module
public import $PROOFS$.Head
public import $PROOFS$.Part10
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

theorem cases_0_25_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_25_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_25_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_100_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_100⟩ using
  group_step with case_101_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_101⟩ using hl_100
  group_step with case_102_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_102⟩ using hl_100 hl_101
  group_step with case_103_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_100 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_101 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_102 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_103 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_103⟩ using hl_100 hl_101 hl_102
  group_none hinv4 hG with ⟨hl_100, hl_101, hl_102, hl_103⟩

theorem cases_0_26_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_26_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_26_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_104_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_104⟩ using
  group_step with case_105_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_105⟩ using hl_104
  group_step with case_106_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_106⟩ using hl_104 hl_105
  group_step with case_107_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_104 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_105 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_106 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_107 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_107⟩ using hl_104 hl_105 hl_106
  group_none hinv4 hG with ⟨hl_104, hl_105, hl_106, hl_107⟩

theorem cases_0_27_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_27_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_27_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_108_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_108⟩ using
  group_step with case_109_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_109⟩ using hl_108
  group_step with case_110_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_110⟩ using hl_108 hl_109
  group_step with case_111_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_108 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_109 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_110 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_111 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_111⟩ using hl_108 hl_109 hl_110
  group_none hinv4 hG with ⟨hl_108, hl_109, hl_110, hl_111⟩

theorem cases_0_28_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_28_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_28_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_112_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_112⟩ using
  group_step with case_113_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_113⟩ using hl_112
  group_step with case_114_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_114⟩ using hl_112 hl_113
  group_step with case_115_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_112 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_113 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_114 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_115 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_115⟩ using hl_112 hl_113 hl_114
  group_none hinv4 hG with ⟨hl_112, hl_113, hl_114, hl_115⟩

theorem cases_0_29_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_29_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_29_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_116_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_116⟩ using
  group_step with case_117_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_117⟩ using hl_116
  group_step with case_118_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_118⟩ using hl_116 hl_117
  group_step with case_119_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_116 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_117 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_118 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_119 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_119⟩ using hl_116 hl_117 hl_118
  group_none hinv4 hG with ⟨hl_116, hl_117, hl_118, hl_119⟩

theorem cases_0_30_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_30_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_30_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_120_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_120⟩ using
  group_step with case_121_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_121⟩ using hl_120
  group_step with case_122_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_122⟩ using hl_120 hl_121
  group_step with case_123_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_120 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_121 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_122 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_123 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_123⟩ using hl_120 hl_121 hl_122
  group_none hinv4 hG with ⟨hl_120, hl_121, hl_122, hl_123⟩

theorem cases_0_31_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_31_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_31_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_124_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_124⟩ using
  group_step with case_125_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_125⟩ using hl_124
  group_step with case_126_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_126⟩ using hl_124 hl_125
  group_step with case_127_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_124 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_125 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_126 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_127 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_127⟩ using hl_124 hl_125 hl_126
  group_none hinv4 hG with ⟨hl_124, hl_125, hl_126, hl_127⟩

theorem cases_0_32_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_32_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_32_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_128_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_128⟩ using
  group_step with case_129_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_129⟩ using hl_128
  group_step with case_130_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_130⟩ using hl_128 hl_129
  group_step with case_131_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_128 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_129 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_130 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_131 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_131⟩ using hl_128 hl_129 hl_130
  group_none hinv4 hG with ⟨hl_128, hl_129, hl_130, hl_131⟩

theorem cases_0_33_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_33_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_33_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_132_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_132⟩ using
  group_step with case_133_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_133⟩ using hl_132
  group_step with case_134_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_134⟩ using hl_132 hl_133
  group_step with case_135_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_132 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_133 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_134 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_135 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_135⟩ using hl_132 hl_133 hl_134
  group_none hinv4 hG with ⟨hl_132, hl_133, hl_134, hl_135⟩

theorem cases_0_34_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_34_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_34_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_136_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_136⟩ using
  group_step with case_137_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_137⟩ using hl_136
  group_step with case_138_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_138⟩ using hl_136 hl_137
  group_step with case_139_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_136 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_137 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_138 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_139 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_139⟩ using hl_136 hl_137 hl_138
  group_none hinv4 hG with ⟨hl_136, hl_137, hl_138, hl_139⟩

theorem cases_0_35_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_35_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_35_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_140_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_140⟩ using
  group_step with case_141_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_141⟩ using hl_140
  group_step with case_142_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_142⟩ using hl_140 hl_141
  group_step with case_143_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_140 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_141 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_142 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_143 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_143⟩ using hl_140 hl_141 hl_142
  group_none hinv4 hG with ⟨hl_140, hl_141, hl_142, hl_143⟩

theorem cases_0_36_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_36_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_36_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_144_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_144⟩ using
  group_step with case_145_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_145⟩ using hl_144
  group_step with case_146_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_146⟩ using hl_144 hl_145
  group_step with case_147_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_144 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_145 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_146 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_147 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_147⟩ using hl_144 hl_145 hl_146
  group_none hinv4 hG with ⟨hl_144, hl_145, hl_146, hl_147⟩

theorem cases_0_37_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_37_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_37_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_148_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_148⟩ using
  group_step with case_149_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_149⟩ using hl_148
  group_step with case_150_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_150⟩ using hl_148 hl_149
  group_step with case_151_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_148 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_149 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_150 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_151 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_151⟩ using hl_148 hl_149 hl_150
  group_none hinv4 hG with ⟨hl_148, hl_149, hl_150, hl_151⟩

theorem cases_0_38_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_38_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_38_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_152_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_152⟩ using
  group_step with case_153_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_153⟩ using hl_152
  group_step with case_154_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_154⟩ using hl_152 hl_153
  group_step with case_155_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_152 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_153 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_154 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_155 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_155⟩ using hl_152 hl_153 hl_154
  group_none hinv4 hG with ⟨hl_152, hl_153, hl_154, hl_155⟩

theorem cases_0_39_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_39_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_39_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_156_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_156⟩ using
  group_step with case_157_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_157⟩ using hl_156
  group_step with case_158_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_158⟩ using hl_156 hl_157
  group_step with case_159_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_156 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_157 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_158 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_159 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_159⟩ using hl_156 hl_157 hl_158
  group_none hinv4 hG with ⟨hl_156, hl_157, hl_158, hl_159⟩

theorem cases_0_40_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_40_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_40_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_160_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_160⟩ using
  group_step with case_161_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_161⟩ using hl_160
  group_step with case_162_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_162⟩ using hl_160 hl_161
  group_step with case_163_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_160 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_161 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_162 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_163 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_163⟩ using hl_160 hl_161 hl_162
  group_none hinv4 hG with ⟨hl_160, hl_161, hl_162, hl_163⟩

theorem cases_0_41_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_41_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_41_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_164_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_164⟩ using
  group_step with case_165_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_165⟩ using hl_164
  group_step with case_166_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_166⟩ using hl_164 hl_165
  group_step with case_167_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_164 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_165 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_166 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_167 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_167⟩ using hl_164 hl_165 hl_166
  group_none hinv4 hG with ⟨hl_164, hl_165, hl_166, hl_167⟩

theorem cases_0_42_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_42_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_42_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_168_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_168⟩ using
  group_step with case_169_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_169⟩ using hl_168
  group_step with case_170_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_170⟩ using hl_168 hl_169
  group_step with case_171_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_168 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_169 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_170 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_171 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_171⟩ using hl_168 hl_169 hl_170
  group_none hinv4 hG with ⟨hl_168, hl_169, hl_170, hl_171⟩

theorem cases_0_43_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_43_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_43_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_172_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_172⟩ using
  group_step with case_173_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_173⟩ using hl_172
  group_step with case_174_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_174⟩ using hl_172 hl_173
  group_step with case_175_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_172 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_173 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_174 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_175 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_175⟩ using hl_172 hl_173 hl_174
  group_none hinv4 hG with ⟨hl_172, hl_173, hl_174, hl_175⟩

theorem cases_0_44_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_44_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_44_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_176_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_176⟩ using
  group_step with case_177_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_177⟩ using hl_176
  group_step with case_178_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_178⟩ using hl_176 hl_177
  group_step with case_179_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_176 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_177 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_178 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_179 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_179⟩ using hl_176 hl_177 hl_178
  group_none hinv4 hG with ⟨hl_176, hl_177, hl_178, hl_179⟩

theorem cases_0_45_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_45_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_45_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_180_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_180⟩ using
  group_step with case_181_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_181⟩ using hl_180
  group_step with case_182_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_182⟩ using hl_180 hl_181
  group_step with case_183_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_180 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_181 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_182 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_183 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_183⟩ using hl_180 hl_181 hl_182
  group_none hinv4 hG with ⟨hl_180, hl_181, hl_182, hl_183⟩

theorem cases_0_46_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_46_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_46_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_184_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_184⟩ using
  group_step with case_185_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_185⟩ using hl_184
  group_step with case_186_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_186⟩ using hl_184 hl_185
  group_step with case_187_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_184 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_185 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_186 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_187 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_187⟩ using hl_184 hl_185 hl_186
  group_none hinv4 hG with ⟨hl_184, hl_185, hl_186, hl_187⟩

theorem cases_0_47_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_47_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_47_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_188_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_188⟩ using
  group_step with case_189_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_189⟩ using hl_188
  group_step with case_190_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_190⟩ using hl_188 hl_189
  group_step with case_191_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_188 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_189 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_190 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_191 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_191⟩ using hl_188 hl_189 hl_190
  group_none hinv4 hG with ⟨hl_188, hl_189, hl_190, hl_191⟩

theorem cases_0_48_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_48_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_48_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_192_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_192⟩ using
  group_step with case_193_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_193⟩ using hl_192
  group_step with case_194_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_194⟩ using hl_192 hl_193
  group_step with case_195_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_192 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_193 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_194 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_195 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_195⟩ using hl_192 hl_193 hl_194
  group_none hinv4 hG with ⟨hl_192, hl_193, hl_194, hl_195⟩

theorem cases_0_49_eo__24eo_5fcmd_5fstep_5fproven_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hg_a0 : StateOK x_a0) :
    cases_0_49_eo__24eo_5fcmd_5fstep_5fproven s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3 = none ∧ EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_49_eo__24eo_5fcmd_5fstep_5fproven
  have hG := Store.Grows.refl s
  group_step with case_196_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] = [] ++ [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_196⟩ using
  group_step with case_197_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_197⟩ using hl_196
  group_step with case_198_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s2 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] from rfl)
    otherwise ⟨hl_198⟩ using hl_196 hl_197
  group_step with case_199_eo__24eo_5fcmd_5fstep_5fproven_spec n ih s3 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 hg_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3
    split (show [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] = [EoCases.__eo_cmd_step_proven.case_196 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_197 x_a0 x_a1 x_a2 x_a3, EoCases.__eo_cmd_step_proven.case_198 x_a0 x_a1 x_a2 x_a3] ++ [EoCases.__eo_cmd_step_proven.case_199 x_a0 x_a1 x_a2 x_a3] ++ [] from rfl)
    otherwise ⟨hl_199⟩ using hl_196 hl_197 hl_198
  group_none hinv4 hG with ⟨hl_196, hl_197, hl_198, hl_199⟩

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

end pathos_compiled_checker
