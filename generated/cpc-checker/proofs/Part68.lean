module
public import $PROOFS$.Head
public import $PROOFS$.Part67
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

theorem case_106_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_106_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_106 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_106 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_106 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_106_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2estr_2eto_5fre.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_106
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s2 e_v4 (by rw [he_v4]; rfl) h_v3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying h_v2 dropping h_v3 he_v4 hinv2 e_v4 s2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_Teq s3 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying dropping h_v2 h_v4 he_v5 hinv3 e_v5 s3 v2 v4
  have h_ite_v8 := (show if_46_eo__24smtx_5ftypeof s4 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_46_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s4 hinv4 h64 as ⟨v6, s5, hinv5, h_v6⟩ growing hG carrying dropping h_v5 v5
      ite_done hinv5 hG with (native_ite_true_rep _ hx_6 h_v6)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v5 hinv4 s4 v5
      ite_done hinv5 hG with (native_ite_false_rep _ hx_6 h_v7))
  store_step with h_ite_v8 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_ite_v8 h_v5 hinv4 s4 v5
  case_done hinv5 hG with h_v8 in EoCases.__smtx_typeof.case_106 using

/-- Case 106 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_106_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_106_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_106 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_106 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_106 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_106_eo__24smtx_5ftypeof s a0 = case_106_eo__24smtx_5ftypeof s a0 from by
    unfold try_106_eo__24smtx_5ftypeof case_106_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_106_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_107_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_107_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_107 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_107 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_107 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_107_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2e_2a.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_107
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_Teq s2 e_v4 (by rw [he_v4]; rfl) h_v2 h_v3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 he_v4 hinv2 e_v4 s2 v2 v3
  have h_ite_v7 := (show if_47_eo__24smtx_5ftypeof s3 v4 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_47_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s3 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying dropping h_v4 v4
      ite_done hinv4 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v4 hinv3 s3 v4
      ite_done hinv4 hG with (native_ite_false_rep _ hx_5 h_v6))
  store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_ite_v7 h_v4 hinv3 s3 v4
  case_done hinv4 hG with h_v7 in EoCases.__smtx_typeof.case_107 using

/-- Case 107 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_107_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_107_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_107 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_107 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_107 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_107_eo__24smtx_5ftypeof s a0 = case_107_eo__24smtx_5ftypeof s a0 from by
    unfold try_107_eo__24smtx_5ftypeof case_107_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_107_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_108_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_108_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_108 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_108 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_108 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_108_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2e_2b.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_108
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_Teq s2 e_v4 (by rw [he_v4]; rfl) h_v2 h_v3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 he_v4 hinv2 e_v4 s2 v2 v3
  have h_ite_v7 := (show if_48_eo__24smtx_5ftypeof s3 v4 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_48_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s3 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying dropping h_v4 v4
      ite_done hinv4 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v4 hinv3 s3 v4
      ite_done hinv4 hG with (native_ite_false_rep _ hx_5 h_v6))
  store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_ite_v7 h_v4 hinv3 s3 v4
  case_done hinv4 hG with h_v7 in EoCases.__smtx_typeof.case_108 using

/-- Case 108 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_108_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_108_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_108 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_108 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_108 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_108_eo__24smtx_5ftypeof s a0 = case_108_eo__24smtx_5ftypeof s a0 from by
    unfold try_108_eo__24smtx_5ftypeof case_108_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_108_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_109_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_109_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_109 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_109 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_109 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_109_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2e_5e.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_109
  store_step with ih.eo__24smtx_5ftypeof s v2 _ hinv h64 hrem h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  store_step with ih.eo__24smtx_5ftypeof_5fre_2e_5e s1 v1 v3 _ _ hinv1 h64 (hG.rem hrem) h_v1 h_v3 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__smtx_typeof.case_109 using

/-- Case 109 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_109_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_109_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_109 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_109 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_109 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_109_eo__24smtx_5ftypeof s a0 = case_109_eo__24smtx_5ftypeof s a0 from by
    unfold try_109_eo__24smtx_5ftypeof case_109_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_109_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_110_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_110_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_110 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_110 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_110 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_110_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2eopt.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_110
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_Teq s2 e_v4 (by rw [he_v4]; rfl) h_v2 h_v3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 he_v4 hinv2 e_v4 s2 v2 v3
  have h_ite_v7 := (show if_49_eo__24smtx_5ftypeof s3 v4 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_49_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s3 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying dropping h_v4 v4
      ite_done hinv4 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v4 hinv3 s3 v4
      ite_done hinv4 hG with (native_ite_false_rep _ hx_5 h_v6))
  store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_ite_v7 h_v4 hinv3 s3 v4
  case_done hinv4 hG with h_v7 in EoCases.__smtx_typeof.case_110 using

/-- Case 110 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_110_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_110_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_110 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_110 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_110 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_110_eo__24smtx_5ftypeof s a0 = case_110_eo__24smtx_5ftypeof s a0 from by
    unfold try_110_eo__24smtx_5ftypeof case_110_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_110_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_111_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_111_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_111 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_111 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_111_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2ecomp.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_111
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_Teq s2 e_v4 (by rw [he_v4]; rfl) h_v2 h_v3 hinv2 h64 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 he_v4 hinv2 e_v4 s2 v2 v3
  have h_ite_v7 := (show if_50_eo__24smtx_5ftypeof s3 v4 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_50_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s3 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying dropping h_v4 v4
      ite_done hinv4 hG with (native_ite_true_rep _ hx_5 h_v5)
    · ite_branch hbv_5
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v4 hinv3 s3 v4
      ite_done hinv4 hG with (native_ite_false_rep _ hx_5 h_v6))
  store_step with h_ite_v7 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_ite_v7 h_v4 hinv3 s3 v4
  case_done hinv4 hG with h_v7 in EoCases.__smtx_typeof.case_111 using

/-- Case 111 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_111_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_111_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_111 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_111 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_111_eo__24smtx_5ftypeof s a0 = case_111_eo__24smtx_5ftypeof s a0 from by
    unfold try_111_eo__24smtx_5ftypeof case_111_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_111_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_112_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_112_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_112 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_112 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_112 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_112_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2erange.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_112
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v3 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s3 e_v6 (by rw [he_v6]; rfl) h_v3 h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v3 h_v5 he_v6 hinv3 e_v6 s3 v3 v5
  have h_ite_v15 := (show if_52_eo__24smtx_5ftypeof s4 v6 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_52_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with ih.eo__24smtx_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v2 h_v6 v2 v6
      store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v7 dropping
      step as ⟨e_v9, he_v9⟩
      store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s6 e_v9 (by rw [he_v9]; rfl) h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v7 dropping h_v8 he_v9 hinv6 e_v9 s6 v8
      step as ⟨e_v10, he_v10⟩
      store_step with Store.native_spec_Teq s7 e_v10 (by rw [he_v10]; rfl) h_v7 h_v9 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v7 h_v9 he_v10 hinv7 e_v10 s7 v7 v9
      have h_ite_v13 := (show if_51_eo__24smtx_5ftypeof s8 v10 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_51_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_native h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 v10
          ite_done hinv9 hG with (native_ite_true_rep _ hx_11 h_v11)
        · ite_branch hbv_11
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s8 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying dropping h_v10 hinv8 s8 v10
          ite_done hinv9 hG with (native_ite_false_rep _ hx_11 h_v12))
      store_step with h_ite_v13 as ⟨v13, s9, hinv9, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v10 hinv8 s8 v10
      ite_done hinv9 hG with (native_ite_true_rep _ hx_7 h_v13)
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s4 hinv4 h64 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_v2 h_v6 hinv4 s4 v2 v6
      ite_done hinv5 hG with (native_ite_false_rep _ hx_7 h_v14))
  store_step with h_ite_v15 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying dropping h_ite_v15 h_v2 h_v6 hinv4 s4 v2 v6
  case_done hinv5 hG with h_v15 in EoCases.__smtx_typeof.case_112 using

/-- Case 112 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_112_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_112_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_112 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_112 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_112 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_112_eo__24smtx_5ftypeof s a0 = case_112_eo__24smtx_5ftypeof s a0 from by
    unfold try_112_eo__24smtx_5ftypeof case_112_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_112_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_113_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_113_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_113 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_113 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_113 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_113_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2e_2b_2b.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_113
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_Teq s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  have h_ite_v13 := (show if_54_eo__24smtx_5ftypeof s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_54_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24smtx_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v2 h_v5 v2 v5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.native_spec_Teq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v6 h_v7 he_v8 hinv5 e_v8 s5 v6 v7
      have h_ite_v11 := (show if_53_eo__24smtx_5ftypeof s6 v8 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_53_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_native h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v8 v8
          ite_done hinv7 hG with (native_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s6 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying dropping h_v8 hinv6 s6 v8
          ite_done hinv7 hG with (native_ite_false_rep _ hx_9 h_v10))
      store_step with h_ite_v11 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v8 hinv6 s6 v8
      ite_done hinv7 hG with (native_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_v2 h_v5 hinv3 s3 v2 v5
      ite_done hinv4 hG with (native_ite_false_rep _ hx_6 h_v12))
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v13 in EoCases.__smtx_typeof.case_113 using

/-- Case 113 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_113_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_113_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_113 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_113 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_113 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_113_eo__24smtx_5ftypeof s a0 = case_113_eo__24smtx_5ftypeof s a0 from by
    unfold try_113_eo__24smtx_5ftypeof case_113_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_113_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_114_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_114_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_114 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_114 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_114 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_114_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2einter.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_114
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_Teq s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  have h_ite_v13 := (show if_56_eo__24smtx_5ftypeof s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_56_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24smtx_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v2 h_v5 v2 v5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.native_spec_Teq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v6 h_v7 he_v8 hinv5 e_v8 s5 v6 v7
      have h_ite_v11 := (show if_55_eo__24smtx_5ftypeof s6 v8 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_55_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_native h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v8 v8
          ite_done hinv7 hG with (native_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s6 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying dropping h_v8 hinv6 s6 v8
          ite_done hinv7 hG with (native_ite_false_rep _ hx_9 h_v10))
      store_step with h_ite_v11 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v8 hinv6 s6 v8
      ite_done hinv7 hG with (native_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_v2 h_v5 hinv3 s3 v2 v5
      ite_done hinv4 hG with (native_ite_false_rep _ hx_6 h_v12))
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v13 in EoCases.__smtx_typeof.case_114 using

/-- Case 114 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_114_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_114_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_114 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_114 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_114 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_114_eo__24smtx_5ftypeof s a0 = case_114_eo__24smtx_5ftypeof s a0 from by
    unfold try_114_eo__24smtx_5ftypeof case_114_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_114_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_115_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_115_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_115 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_115 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_115 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_115_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2eunion.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_115
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_Teq s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  have h_ite_v13 := (show if_58_eo__24smtx_5ftypeof s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_58_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24smtx_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v2 h_v5 v2 v5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.native_spec_Teq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v6 h_v7 he_v8 hinv5 e_v8 s5 v6 v7
      have h_ite_v11 := (show if_57_eo__24smtx_5ftypeof s6 v8 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_57_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_native h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v8 v8
          ite_done hinv7 hG with (native_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s6 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying dropping h_v8 hinv6 s6 v8
          ite_done hinv7 hG with (native_ite_false_rep _ hx_9 h_v10))
      store_step with h_ite_v11 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v8 hinv6 s6 v8
      ite_done hinv7 hG with (native_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_v2 h_v5 hinv3 s3 v2 v5
      ite_done hinv4 hG with (native_ite_false_rep _ hx_6 h_v12))
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v13 in EoCases.__smtx_typeof.case_115 using

/-- Case 115 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_115_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_115_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_115 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_115 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_115 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_115_eo__24smtx_5ftypeof s a0 = case_115_eo__24smtx_5ftypeof s a0 from by
    unfold try_115_eo__24smtx_5ftypeof case_115_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_115_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_116_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_116_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_116 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_116 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_116 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_116_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2ediff.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_116
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with Store.native_spec_Teq s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  have h_ite_v13 := (show if_60_eo__24smtx_5ftypeof s3 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_60_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
    · ite_branch hbv_6
      store_step with ih.eo__24smtx_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v2 h_v5 v2 v5
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping
      step as ⟨e_v8, he_v8⟩
      store_step with Store.native_spec_Teq s5 e_v8 (by rw [he_v8]; rfl) h_v6 h_v7 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v6 h_v7 he_v8 hinv5 e_v8 s5 v6 v7
      have h_ite_v11 := (show if_59_eo__24smtx_5ftypeof s6 v8 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_59_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_native h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s6 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v8 v8
          ite_done hinv7 hG with (native_ite_true_rep _ hx_9 h_v9)
        · ite_branch hbv_9
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s6 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying dropping h_v8 hinv6 s6 v8
          ite_done hinv7 hG with (native_ite_false_rep _ hx_9 h_v10))
      store_step with h_ite_v11 as ⟨v11, s7, hinv7, h_v11⟩ growing hG carrying dropping h_ite_v11 h_v8 hinv6 s6 v8
      ite_done hinv7 hG with (native_ite_true_rep _ hx_6 h_v11)
    · ite_branch hbv_6
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_v2 h_v5 hinv3 s3 v2 v5
      ite_done hinv4 hG with (native_ite_false_rep _ hx_6 h_v12))
  store_step with h_ite_v13 as ⟨v13, s4, hinv4, h_v13⟩ growing hG carrying dropping h_ite_v13 h_v2 h_v5 hinv3 s3 v2 v5
  case_done hinv4 hG with h_v13 in EoCases.__smtx_typeof.case_116 using

/-- Case 116 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_116_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_116_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_116 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_116 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_116 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_116_eo__24smtx_5ftypeof s a0 = case_116_eo__24smtx_5ftypeof s a0 from by
    unfold try_116_eo__24smtx_5ftypeof case_116_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_116_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_117_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_117_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_117 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_117 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_117 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_117_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ere_2eloop.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_117
  store_step with ih.eo__24smtx_5ftypeof s v3 _ hinv h64 hrem h_v3 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v1 h_v2 dropping h_a0 h_v3 v3
  store_step with ih.eo__24smtx_5ftypeof_5fre_2eloop s1 v1 v2 v4 _ _ _ hinv1 h64 (hG.rem hrem) h_v1 h_v2 h_v4 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying dropping h_v1 h_v2 h_v4 hinv1 s1 v1 v2 v4
  case_done hinv2 hG with h_v5 in EoCases.__smtx_typeof.case_117 using

/-- Case 117 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_117_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_117_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_117 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_117 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_117 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_117_eo__24smtx_5ftypeof s a0 = case_117_eo__24smtx_5ftypeof s a0 from by
    unfold try_117_eo__24smtx_5ftypeof case_117_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_117_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_118_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_118_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_118 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_118 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_118 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_118_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2estr_2ein_5fre.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_118
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v3 dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s3 e_v6 (by rw [he_v6]; rfl) h_v3 h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v3 h_v5 he_v6 hinv3 e_v6 s3 v3 v5
  have h_ite_v14 := (show if_62_eo__24smtx_5ftypeof s4 v6 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_62_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with ih.eo__24smtx_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v2 h_v6 v2 v6
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v7 dropping
      step as ⟨e_v9, he_v9⟩
      store_step with Store.native_spec_Teq s6 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv6 e_v9 s6 v7 v8
      have h_ite_v12 := (show if_61_eo__24smtx_5ftypeof s7 v9 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_61_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        rcases Store.boolean_value_native h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
        · ite_branch hbv_10
          store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s7 hinv7 h64 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v9 v9
          ite_done hinv8 hG with (native_ite_true_rep _ hx_10 h_v10)
        · ite_branch hbv_10
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s7 hinv7 h64 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying dropping h_v9 hinv7 s7 v9
          ite_done hinv8 hG with (native_ite_false_rep _ hx_10 h_v11))
      store_step with h_ite_v12 as ⟨v12, s8, hinv8, h_v12⟩ growing hG carrying dropping h_ite_v12 h_v9 hinv7 s7 v9
      ite_done hinv8 hG with (native_ite_true_rep _ hx_7 h_v12)
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s4 hinv4 h64 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v2 h_v6 hinv4 s4 v2 v6
      ite_done hinv5 hG with (native_ite_false_rep _ hx_7 h_v13))
  store_step with h_ite_v14 as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying dropping h_ite_v14 h_v2 h_v6 hinv4 s4 v2 v6
  case_done hinv5 hG with h_v14 in EoCases.__smtx_typeof.case_118 using

/-- Case 118 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_118_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_118_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_118 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_118 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_118 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_118_eo__24smtx_5ftypeof s a0 = case_118_eo__24smtx_5ftypeof s a0 from by
    unfold try_118_eo__24smtx_5ftypeof case_118_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_118_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_119_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_119_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_119 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_119 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_119 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_119_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eseq_2eunit.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_119
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_v1 dropping h_a0
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s1 e_v3 (by rw [he_v3]; rfl) h_v2 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v1 dropping h_v2 he_v3 hinv1 e_v3 s1 v2
  store_step with ih.eo__24smtx_5ftypeof s2 v1 _ hinv2 h64 (hG.rem hrem) h_v1 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying h_v3 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s3 e_v5 (by rw [he_v5]; rfl) h_v4 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying h_v3 dropping h_v4 he_v5 hinv3 e_v5 s3 v4
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s4 v3 v5 _ _ hinv4 h64 (hG.rem hrem) h_v3 h_v5 as ⟨v6, s5, hinv5, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv4 s4 v3 v5
  case_done hinv5 hG with h_v6 in EoCases.__smtx_typeof.case_119 using

/-- Case 119 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_119_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_119_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_119 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_119 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_119 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_119_eo__24smtx_5ftypeof s a0 = case_119_eo__24smtx_5ftypeof s a0 from by
    unfold try_119_eo__24smtx_5ftypeof case_119_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_119_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_120_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_120_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_120 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_120 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_120 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_120_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eseq_2enth.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_120
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fseq_2enth s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_120 using

/-- Case 120 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_120_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_120_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_120 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_120 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_120 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_120_eo__24smtx_5ftypeof s a0 = case_120_eo__24smtx_5ftypeof s a0 from by
    unfold try_120_eo__24smtx_5ftypeof case_120_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_120_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_121_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_121_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_121 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_121 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_121 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_121_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2estr_2eindexof_5fre_5fsplit.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_121
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v2 h_v3 h_v4 dropping hinv1 s1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s2 e_v6 (by rw [he_v6]; rfl) h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 h_v3 h_v4 dropping h_v5 he_v6 hinv2 e_v6 s2 v5
  step as ⟨e_v7, he_v7⟩
  store_step with Store.native_spec_Teq s3 e_v7 (by rw [he_v7]; rfl) h_v4 h_v6 hinv3 h64 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v2 h_v3 dropping h_v4 h_v6 he_v7 hinv3 e_v7 s3 v4 v6
  have h_ite_v20 := (show if_65_eo__24smtx_5ftypeof s4 v7 v2 v3 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_65_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with ih.eo__24smtx_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying h_v3 dropping h_v2 h_v7 v2 v7
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s5 hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v3 h_v8 dropping
      step as ⟨e_v10, he_v10⟩
      store_step with Store.native_spec_Teq s6 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v3 dropping h_v8 h_v9 he_v10 hinv6 e_v10 s6 v8 v9
      have h_ite_v18 := (show if_64_eo__24smtx_5ftypeof s7 v10 v3 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_64_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        rcases Store.boolean_value_native h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          store_step with ih.eo__24smtx_5ftypeof s7 v3 _ hinv7 h64 (hG.rem hrem) h_v3 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying dropping h_v10 h_v3 v10 v3
          store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s8 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v11 dropping
          step as ⟨e_v13, he_v13⟩
          store_step with Store.native_spec_Teq s9 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv9 h64 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying dropping h_v11 h_v12 he_v13 hinv9 e_v13 s9 v11 v12
          have h_ite_v16 := (show if_63_eo__24smtx_5ftypeof s10 v13 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_63_eo__24smtx_5ftypeof
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s10
            rcases Store.boolean_value_native h_v13 with ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩
            · ite_branch hbv_14
              store_step with CtorSpec.eo__24emb_5ftsm_2eInt.constant s10 hinv10 h64 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying dropping h_v13 v13
              ite_done hinv11 hG with (native_ite_true_rep _ hx_14 h_v14)
            · ite_branch hbv_14
              store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s10 hinv10 h64 as ⟨v15, s11, hinv11, h_v15⟩ growing hG carrying dropping h_v13 hinv10 s10 v13
              ite_done hinv11 hG with (native_ite_false_rep _ hx_14 h_v15))
          store_step with h_ite_v16 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_ite_v16 h_v13 hinv10 s10 v13
          ite_done hinv11 hG with (native_ite_true_rep _ hx_11 h_v16)
        · ite_branch hbv_11
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s7 hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying dropping h_v10 h_v3 hinv7 s7 v10 v3
          ite_done hinv8 hG with (native_ite_false_rep _ hx_11 h_v17))
      store_step with h_ite_v18 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v10 h_v3 hinv7 s7 v10 v3
      ite_done hinv8 hG with (native_ite_true_rep _ hx_8 h_v18)
    · ite_branch hbv_8
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying dropping h_v2 h_v3 h_v7 hinv4 s4 v2 v3 v7
      ite_done hinv5 hG with (native_ite_false_rep _ hx_8 h_v19))
  store_step with h_ite_v20 as ⟨v20, s5, hinv5, h_v20⟩ growing hG carrying dropping h_ite_v20 h_v2 h_v3 h_v7 hinv4 s4 v2 v3 v7
  case_done hinv5 hG with h_v20 in EoCases.__smtx_typeof.case_121 using

/-- Case 121 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_121_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_121_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_121 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_121 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_121 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_121_eo__24smtx_5ftypeof s a0 = case_121_eo__24smtx_5ftypeof s a0 from by
    unfold try_121_eo__24smtx_5ftypeof case_121_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_121_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_122_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_122_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_122 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_122 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_122 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_122_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eseq_5fdiff.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_122
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fseq_5fdiff s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_122 using

/-- Case 122 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_122_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_122_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_122 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_122 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_122 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_122_eo__24smtx_5ftypeof s a0 = case_122_eo__24smtx_5ftypeof s a0 from by
    unfold try_122_eo__24smtx_5ftypeof case_122_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_122_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_123_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_123_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_123 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_123 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_123 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_123_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_123
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v3 h_v4 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof s2 v3 _ hinv2 h64 (hG.rem hrem) h_v3 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_v3 hinv2 s2 v3
  store_step with ih.eo__24smtx_5ftypeof_5fstr_2eindexof s3 v4 v5 v6 _ _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v5 h_v6 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv3 s3 v4 v5 v6
  case_done hinv4 hG with h_v7 in EoCases.__smtx_typeof.case_123 using

/-- Case 123 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_123_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_123_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_123 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_123 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_123 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_123_eo__24smtx_5ftypeof s a0 = case_123_eo__24smtx_5ftypeof s a0 from by
    unfold try_123_eo__24smtx_5ftypeof case_123_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_123_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_124_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_124_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_124 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_124 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_124 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_124_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2e_40strings_5foccur_5findex_5fre.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_124
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eChar.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v2 h_v3 h_v4 dropping hinv1 s1
  step as ⟨e_v6, he_v6⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSeq.construct s2 e_v6 (by rw [he_v6]; rfl) h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 h_v3 h_v4 dropping h_v5 he_v6 hinv2 e_v6 s2 v5
  step as ⟨e_v7, he_v7⟩
  store_step with Store.native_spec_Teq s3 e_v7 (by rw [he_v7]; rfl) h_v4 h_v6 hinv3 h64 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v2 h_v3 dropping h_v4 h_v6 he_v7 hinv3 e_v7 s3 v4 v6
  have h_ite_v20 := (show if_68_eo__24smtx_5ftypeof s4 v7 v2 v3 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_68_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_native h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      store_step with ih.eo__24smtx_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying h_v3 dropping h_v2 h_v7 v2 v7
      store_step with CtorSpec.eo__24emb_5ftsm_2eRegLan.constant s5 hinv5 h64 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying h_v3 h_v8 dropping
      step as ⟨e_v10, he_v10⟩
      store_step with Store.native_spec_Teq s6 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv6 h64 as ⟨v10, s7, hinv7, h_v10⟩ growing hG carrying h_v3 dropping h_v8 h_v9 he_v10 hinv6 e_v10 s6 v8 v9
      have h_ite_v18 := (show if_67_eo__24smtx_5ftypeof s7 v10 v3 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_67_eo__24smtx_5ftypeof
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        rcases Store.boolean_value_native h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          store_step with ih.eo__24smtx_5ftypeof s7 v3 _ hinv7 h64 (hG.rem hrem) h_v3 as ⟨v11, s8, hinv8, h_v11⟩ growing hG carrying dropping h_v10 h_v3 v10 v3
          store_step with CtorSpec.eo__24emb_5ftsm_2eInt.constant s8 hinv8 h64 as ⟨v12, s9, hinv9, h_v12⟩ growing hG carrying h_v11 dropping
          step as ⟨e_v13, he_v13⟩
          store_step with Store.native_spec_Teq s9 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv9 h64 as ⟨v13, s10, hinv10, h_v13⟩ growing hG carrying dropping h_v11 h_v12 he_v13 hinv9 e_v13 s9 v11 v12
          have h_ite_v16 := (show if_66_eo__24smtx_5ftypeof s10 v13 ⦃ r s' => s'.Inv ∧ s10.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
            unfold if_66_eo__24smtx_5ftypeof
            have hrem := (hG.rem hrem)
            have hG := Store.Grows.refl s10
            rcases Store.boolean_value_native h_v13 with ⟨hx_14, hbv_14⟩ | ⟨hx_14, hbv_14⟩
            · ite_branch hbv_14
              store_step with CtorSpec.eo__24emb_5ftsm_2eInt.constant s10 hinv10 h64 as ⟨v14, s11, hinv11, h_v14⟩ growing hG carrying dropping h_v13 v13
              ite_done hinv11 hG with (native_ite_true_rep _ hx_14 h_v14)
            · ite_branch hbv_14
              store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s10 hinv10 h64 as ⟨v15, s11, hinv11, h_v15⟩ growing hG carrying dropping h_v13 hinv10 s10 v13
              ite_done hinv11 hG with (native_ite_false_rep _ hx_14 h_v15))
          store_step with h_ite_v16 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_ite_v16 h_v13 hinv10 s10 v13
          ite_done hinv11 hG with (native_ite_true_rep _ hx_11 h_v16)
        · ite_branch hbv_11
          store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s7 hinv7 h64 as ⟨v17, s8, hinv8, h_v17⟩ growing hG carrying dropping h_v10 h_v3 hinv7 s7 v10 v3
          ite_done hinv8 hG with (native_ite_false_rep _ hx_11 h_v17))
      store_step with h_ite_v18 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying dropping h_ite_v18 h_v10 h_v3 hinv7 s7 v10 v3
      ite_done hinv8 hG with (native_ite_true_rep _ hx_8 h_v18)
    · ite_branch hbv_8
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying dropping h_v2 h_v3 h_v7 hinv4 s4 v2 v3 v7
      ite_done hinv5 hG with (native_ite_false_rep _ hx_8 h_v19))
  store_step with h_ite_v20 as ⟨v20, s5, hinv5, h_v20⟩ growing hG carrying dropping h_ite_v20 h_v2 h_v3 h_v7 hinv4 s4 v2 v3 v7
  case_done hinv5 hG with h_v20 in EoCases.__smtx_typeof.case_124 using

/-- Case 124 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_124_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_124_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_124 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_124 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_124 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_124_eo__24smtx_5ftypeof s a0 = case_124_eo__24smtx_5ftypeof s a0 from by
    unfold try_124_eo__24smtx_5ftypeof case_124_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_124_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_125_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_125_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_125 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_125 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_125 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_125_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2echoice.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_125
  store_step with ih.eo__24smtx_5ftypeof s v3 _ hinv h64 hrem h_v3 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v3 v1 v3
  store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv1 s1
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  have h_ite_v9 := (show if_69_eo__24smtx_5ftypeof s3 v6 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_69_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s3 v2 v2 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v2 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_v2 h_v6 v2 v6
      ite_done hinv4 hG with (native_ite_true_rep _ hx_7 h_v7)
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v8, s4, hinv4, h_v8⟩ growing hG carrying dropping h_v2 h_v6 hinv3 s3 v2 v6
      ite_done hinv4 hG with (native_ite_false_rep _ hx_7 h_v8))
  store_step with h_ite_v9 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_ite_v9 h_v2 h_v6 hinv3 s3 v2 v6
  case_done hinv4 hG with h_v9 in EoCases.__smtx_typeof.case_125 using

/-- Case 125 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_125_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_125_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_125 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_125 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_125 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_125_eo__24smtx_5ftypeof s a0 = case_125_eo__24smtx_5ftypeof s a0 from by
    unfold try_125_eo__24smtx_5ftypeof case_125_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_125_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_126_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_126_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_126 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_126 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_126 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_126_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_126
  step as ⟨e_v2, he_v2⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSet.construct s e_v2 (by rw [he_v2]; rfl) h_v1 hinv h64 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_v1 dropping h_a0 he_v2 e_v2
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSet.construct s1 e_v3 (by rw [he_v3]; rfl) h_v1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping h_v1 he_v3 hinv1 e_v3 s1 v1
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s2 v2 v3 _ _ hinv2 h64 (hG.rem hrem) h_v2 h_v3 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv2 s2 v2 v3
  case_done hinv3 hG with h_v4 in EoCases.__smtx_typeof.case_126 using

/-- Case 126 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_126_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_126_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_126 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_126 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_126 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_126_eo__24smtx_5ftypeof s a0 = case_126_eo__24smtx_5ftypeof s a0 from by
    unfold try_126_eo__24smtx_5ftypeof case_126_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_126_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_127_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_127_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_127 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_127 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_127 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_127_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2esingleton.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_127
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_v1 dropping h_a0
  step as ⟨e_v3, he_v3⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSet.construct s1 e_v3 (by rw [he_v3]; rfl) h_v2 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v1 dropping h_v2 he_v3 hinv1 e_v3 s1 v2
  store_step with ih.eo__24smtx_5ftypeof s2 v1 _ hinv2 h64 (hG.rem hrem) h_v1 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying h_v3 dropping h_v1 hinv2 s2 v1
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eSet.construct s3 e_v5 (by rw [he_v5]; rfl) h_v4 hinv3 h64 as ⟨v5, s4, hinv4, h_v5⟩ growing hG carrying h_v3 dropping h_v4 he_v5 hinv3 e_v5 s3 v4
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s4 v3 v5 _ _ hinv4 h64 (hG.rem hrem) h_v3 h_v5 as ⟨v6, s5, hinv5, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv4 s4 v3 v5
  case_done hinv5 hG with h_v6 in EoCases.__smtx_typeof.case_127 using

/-- Case 127 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_127_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_127_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_127 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_127 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_127 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_127_eo__24smtx_5ftypeof s a0 = case_127_eo__24smtx_5ftypeof s a0 from by
    unfold try_127_eo__24smtx_5ftypeof case_127_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_127_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_128_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_128_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_128 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_128 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_128 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_128_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2eunion.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_128
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fsets_5fop_5f2 s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_128 using

/-- Case 128 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_128_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_128_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_128 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_128 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_128 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_128_eo__24smtx_5ftypeof s a0 = case_128_eo__24smtx_5ftypeof s a0 from by
    unfold try_128_eo__24smtx_5ftypeof case_128_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_128_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_129_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_129_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_129 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_129 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_129 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_129_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2einter.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_129
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fsets_5fop_5f2 s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_129 using

/-- Case 129 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_129_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_129_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_129 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_129 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_129 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_129_eo__24smtx_5ftypeof s a0 = case_129_eo__24smtx_5ftypeof s a0 from by
    unfold try_129_eo__24smtx_5ftypeof case_129_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_129_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_130_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_130_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_130 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_130 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_130 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_130_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2eminus.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_130
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fsets_5fop_5f2 s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_130 using

/-- Case 130 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_130_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_130_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_130 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_130 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_130 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_130_eo__24smtx_5ftypeof s a0 = case_130_eo__24smtx_5ftypeof s a0 from by
    unfold try_130_eo__24smtx_5ftypeof case_130_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_130_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_131_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_131_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_131 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_131 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_131 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_131_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2emember.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_131
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fset_2emember s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_131 using

/-- Case 131 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_131_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_131_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_131 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_131 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_131 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_131_eo__24smtx_5ftypeof s a0 = case_131_eo__24smtx_5ftypeof s a0 from by
    unfold try_131_eo__24smtx_5ftypeof case_131_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_131_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_132_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_132_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_132 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_132 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_132 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_132_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eset_2esubset.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_132
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 h_v4 dropping hinv2 s2
  store_step with ih.eo__24smtx_5ftypeof_5fsets_5fop_5f2_5fret s3 v3 v4 v5 _ _ _ hinv3 h64 (hG.rem hrem) h_v3 h_v4 h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  case_done hinv4 hG with h_v6 in EoCases.__smtx_typeof.case_132 using

/-- Case 132 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_132_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_132_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_132 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_132 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_132 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_132_eo__24smtx_5ftypeof s a0 = case_132_eo__24smtx_5ftypeof s a0 from by
    unfold try_132_eo__24smtx_5ftypeof case_132_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_132_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_133_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_133_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_133 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_133 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_133 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_133_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2e_2f.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_133
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with CtorSpec.eo__24emb_5ftsm_2eReal.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 h_v4 dropping hinv2 s2
  store_step with ih.eo__24smtx_5ftypeof_5farith_5foverload_5fop_5f2_5fret s3 v3 v4 v5 _ _ _ hinv3 h64 (hG.rem hrem) h_v3 h_v4 h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  case_done hinv4 hG with h_v6 in EoCases.__smtx_typeof.case_133 using

/-- Case 133 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_133_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_133_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_133 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_133 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_133 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_133_eo__24smtx_5ftypeof s a0 = case_133_eo__24smtx_5ftypeof s a0 from by
    unfold try_133_eo__24smtx_5ftypeof case_133_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_133_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_134_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_134_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_134 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_134 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_134 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_134_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2e_2f_5ftotal.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_134
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with CtorSpec.eo__24emb_5ftsm_2eReal.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 h_v4 dropping hinv2 s2
  store_step with ih.eo__24smtx_5ftypeof_5farith_5foverload_5fop_5f2_5fret s3 v3 v4 v5 _ _ _ hinv3 h64 (hG.rem hrem) h_v3 h_v4 h_v5 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v3 h_v4 h_v5 hinv3 s3 v3 v4 v5
  case_done hinv4 hG with h_v6 in EoCases.__smtx_typeof.case_134 using

/-- Case 134 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_134_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_134_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_134 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_134 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_134 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_134_eo__24smtx_5ftypeof s a0 = case_134_eo__24smtx_5ftypeof s a0 from by
    unfold try_134_eo__24smtx_5ftypeof case_134_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_134_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_135_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_135_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_135 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_135 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_135 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_135_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eforall.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_135
  store_step with ih.eo__24smtx_5ftypeof s v3 _ hinv h64 hrem h_v3 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v3 v1 v3
  store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv1 s1
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  have h_ite_v10 := (show if_70_eo__24smtx_5ftypeof s3 v6 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_70_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s3 hinv3 h64 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v2 dropping h_v6 v6
      store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s4 v2 v7 _ _ hinv4 h64 (hG.rem hrem) h_v2 h_v7 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_v2 h_v7 v2 v7
      ite_done hinv5 hG with (native_ite_true_rep _ hx_7 h_v8)
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v6 hinv3 s3 v2 v6
      ite_done hinv4 hG with (native_ite_false_rep _ hx_7 h_v9))
  store_step with h_ite_v10 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying dropping h_ite_v10 h_v2 h_v6 hinv3 s3 v2 v6
  case_done hinv4 hG with h_v10 in EoCases.__smtx_typeof.case_135 using

/-- Case 135 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_135_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_135_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_135 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_135 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_135 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_135_eo__24smtx_5ftypeof s a0 = case_135_eo__24smtx_5ftypeof s a0 from by
    unfold try_135_eo__24smtx_5ftypeof case_135_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_135_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_136_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_136_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_136 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_136 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_136 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_136_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eexists.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_136
  store_step with ih.eo__24smtx_5ftypeof s v3 _ hinv h64 hrem h_v3 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v3 v1 v3
  store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s1 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv1 s1
  step as ⟨e_v6, he_v6⟩
  store_step with Store.native_spec_Teq s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  have h_ite_v10 := (show if_71_eo__24smtx_5ftypeof s3 v6 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (SmtEval.native_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_71_eo__24smtx_5ftypeof
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_native h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s3 hinv3 h64 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v2 dropping h_v6 v6
      store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s4 v2 v7 _ _ hinv4 h64 (hG.rem hrem) h_v2 h_v7 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_v2 h_v7 v2 v7
      ite_done hinv5 hG with (native_ite_true_rep _ hx_7 h_v8)
    · ite_branch hbv_7
      store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v6 hinv3 s3 v2 v6
      ite_done hinv4 hG with (native_ite_false_rep _ hx_7 h_v9))
  store_step with h_ite_v10 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying dropping h_ite_v10 h_v2 h_v6 hinv3 s3 v2 v6
  case_done hinv4 hG with h_v10 in EoCases.__smtx_typeof.case_136 using

/-- Case 136 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_136_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_136_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_136 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_136 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_136 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_136_eo__24smtx_5ftypeof s a0 = case_136_eo__24smtx_5ftypeof s a0 from by
    unfold try_136_eo__24smtx_5ftypeof case_136_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_136_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_137_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_137_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_137 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_137 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_137 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_137_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2ebind.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_137
  store_step with ih.eo__24smtx_5ftypeof s v2 _ hinv h64 hrem h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  store_step with ih.eo__24smtx_5ftypeof_5fbindings s1 v1 v3 _ _ hinv1 h64 (hG.rem hrem) h_v1 h_v3 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__smtx_typeof.case_137 using

/-- Case 137 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_137_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_137_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_137 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_137 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_137 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_137_eo__24smtx_5ftypeof s a0 = case_137_eo__24smtx_5ftypeof s a0 from by
    unfold try_137_eo__24smtx_5ftypeof case_137_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_137_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_138_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_138_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_138 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_138 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_138 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_138_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eint_5fto_5fbv.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_138
  store_step with ih.eo__24smtx_5ftypeof s v2 _ hinv h64 hrem h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  store_step with ih.eo__24smtx_5ftypeof_5fint_5fto_5fbv s1 v1 v3 _ _ hinv1 h64 (hG.rem hrem) h_v1 h_v3 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__smtx_typeof.case_138 using

/-- Case 138 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_138_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_138_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_138 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_138 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_138 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_138_eo__24smtx_5ftypeof s a0 = case_138_eo__24smtx_5ftypeof s a0 from by
    unfold try_138_eo__24smtx_5ftypeof case_138_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_138_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_139_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_139_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_139 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_139 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_139 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_139_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eubv_5fto_5fint.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_139
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eInt.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  store_step with ih.eo__24smtx_5ftypeof_5fbv_5fop_5f1_5fret s2 v2 v3 _ _ hinv2 h64 (hG.rem hrem) h_v2 h_v3 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv2 s2 v2 v3
  case_done hinv3 hG with h_v4 in EoCases.__smtx_typeof.case_139 using

/-- Case 139 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_139_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_139_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_139 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_139 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_139 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_139_eo__24smtx_5ftypeof s a0 = case_139_eo__24smtx_5ftypeof s a0 from by
    unfold try_139_eo__24smtx_5ftypeof case_139_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_139_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_140_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_140_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_140 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_140 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_140 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_140_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2esbv_5fto_5fint.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__smtx_typeof.case_140
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying dropping h_a0 h_v1 v1
  store_step with CtorSpec.eo__24emb_5ftsm_2eInt.constant s1 hinv1 h64 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying h_v2 dropping hinv1 s1
  store_step with ih.eo__24smtx_5ftypeof_5fbv_5fop_5f1_5fret s2 v2 v3 _ _ hinv2 h64 (hG.rem hrem) h_v2 h_v3 as ⟨v4, s3, hinv3, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv2 s2 v2 v3
  case_done hinv3 hG with h_v4 in EoCases.__smtx_typeof.case_140 using

/-- Case 140 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_140_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_140_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_140 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_140 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_140 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_140_eo__24smtx_5ftypeof s a0 = case_140_eo__24smtx_5ftypeof s a0 from by
    unfold try_140_eo__24smtx_5ftypeof case_140_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_140_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_141_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_141_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_141 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_141 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_141 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_141_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eDtCons.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__smtx_typeof.case_141
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s e_v4 (by rw [he_v4]; rfl) h_v1 h_v2 hinv h64 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v1 h_v2 h_v3 dropping h_a0 he_v4 e_v4
  step as ⟨e_v5, he_v5⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s1 e_v5 (by rw [he_v5]; rfl) h_v1 h_v2 hinv1 h64 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v1 h_v2 h_v3 h_v4 dropping he_v5 hinv1 e_v5 s1
  store_step with ih.eo__24smtx_5fdd_5flookup s2 v1 v2 _ _ hinv2 h64 (hG.rem hrem) h_v1 h_v2 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v2 h_v3 h_v4 h_v5 dropping h_v1 hinv2 s2 v1
  store_step with ih.eo__24smtx_5fdt_5fresolve s3 v6 v2 _ _ hinv3 h64 (hG.rem hrem) h_v6 h_v2 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying h_v3 h_v4 h_v5 dropping h_v2 h_v6 hinv3 s3 v2 v6
  store_step with ih.eo__24smtx_5ftypeof_5fdt_5fcons_5frec s4 v5 v7 v3 _ _ _ hinv4 h64 (hG.rem hrem) h_v5 h_v7 h_v3 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying h_v4 dropping h_v3 h_v5 h_v7 hinv4 s4 v3 v5 v7
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s5 v4 v8 _ _ hinv5 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s6, hinv6, h_v9⟩ growing hG carrying dropping h_v4 h_v8 hinv5 s5 v4 v8
  case_done hinv6 hG with h_v9 in EoCases.__smtx_typeof.case_141 using

/-- Case 141 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_141_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_141_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_141 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_141 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_141 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_141_eo__24smtx_5ftypeof s a0 = case_141_eo__24smtx_5ftypeof s a0 from by
    unfold try_141_eo__24smtx_5ftypeof case_141_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_141_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_142_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_142_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_142 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_142 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_142 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_142_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eApply.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_142
  pat_destruct CtorSpec.eo__24emb_5fsm_2eDtSel.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__smtx_typeof.case_142
  store_step with ih.eo__24smtx_5fret_5ftypeof_5fsel s v4 v5 v6 v7 _ _ _ _ hinv h64 hrem h_v4 h_v5 h_v6 h_v7 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 h_v7 dropping h_a0 h_v1 v1
  step as ⟨e_v9, he_v9⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s1 e_v9 (by rw [he_v9]; rfl) h_v4 h_v5 hinv1 h64 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping he_v9 hinv1 e_v9 s1
  store_step with ih.eo__24smtx_5fret_5ftypeof_5fsel s2 v4 v5 v6 v7 _ _ _ _ hinv2 h64 (hG.rem hrem) h_v4 h_v5 h_v6 h_v7 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_v2 h_v8 h_v9 dropping h_v4 h_v5 h_v6 h_v7 hinv2 s2 v4 v5 v6 v7
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eFunType.construct s3 e_v11 (by rw [he_v11]; rfl) h_v9 h_v10 hinv3 h64 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying h_v2 h_v8 dropping h_v10 h_v9 he_v11 hinv3 e_v11 s3 v10 v9
  store_step with ih.eo__24smtx_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v8 h_v11 dropping h_v2 hinv4 s4 v2
  store_step with ih.eo__24smtx_5ftypeof_5fapply s5 v11 v12 _ _ hinv5 h64 (hG.rem hrem) h_v11 h_v12 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v8 dropping h_v11 h_v12 hinv5 s5 v11 v12
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s6 v8 v13 _ _ hinv6 h64 (hG.rem hrem) h_v8 h_v13 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying dropping h_v13 h_v8 hinv6 s6 v13 v8
  case_done hinv7 hG with h_v14 in EoCases.__smtx_typeof.case_142 using

/-- Case 142 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_142_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_142_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_142 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_142 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_142 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_142_eo__24smtx_5ftypeof s a0 = case_142_eo__24smtx_5ftypeof s a0 from by
    unfold try_142_eo__24smtx_5ftypeof case_142_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_142_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_143_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_143_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_143 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_143 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_143 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_143_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eApply.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_143
  pat_destruct CtorSpec.eo__24emb_5fsm_2eDtTester.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ ⟨v6, x_v6, h_v6⟩ else hinv hG in EoCases.__smtx_typeof.case_143
  step as ⟨e_v7, he_v7⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s e_v7 (by rw [he_v7]; rfl) h_v4 h_v5 hinv h64 as ⟨v7, s1, hinv1, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 dropping h_a0 h_v1 he_v7 e_v7 v1
  store_step with ih.eo__24smtx_5fdd_5flookup s1 v4 v5 _ _ hinv1 h64 (hG.rem hrem) h_v4 h_v5 as ⟨v8, s2, hinv2, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 h_v7 dropping hinv1 s1
  store_step with ih.eo__24smtx_5fdt_5fresolve s2 v8 v5 _ _ hinv2 h64 (hG.rem hrem) h_v8 h_v5 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 h_v7 dropping h_v8 hinv2 s2 v8
  store_step with ih.eo__24smtx_5ftypeof_5fdt_5fcons_5frec s3 v7 v9 v6 _ _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v9 h_v6 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 h_v7 h_v9 hinv3 s3 v6 v7 v9
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eDatatype.construct s4 e_v11 (by rw [he_v11]; rfl) h_v4 h_v5 hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v4 h_v5 he_v11 hinv4 e_v11 s4 v4 v5
  store_step with CtorSpec.eo__24emb_5ftsm_2eBool.constant s5 hinv5 h64 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 h_v10 h_v11 dropping hinv5 s5
  step as ⟨e_v13, he_v13⟩
  store_step with CtorSpec.eo__24emb_5ftsm_2eFunType.construct s6 e_v13 (by rw [he_v13]; rfl) h_v11 h_v12 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v2 h_v10 dropping h_v11 h_v12 he_v13 hinv6 e_v13 s6 v11 v12
  store_step with ih.eo__24smtx_5ftypeof s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v14, s8, hinv8, h_v14⟩ growing hG carrying h_v10 h_v13 dropping h_v2 hinv7 s7 v2
  store_step with ih.eo__24smtx_5ftypeof_5fapply s8 v13 v14 _ _ hinv8 h64 (hG.rem hrem) h_v13 h_v14 as ⟨v15, s9, hinv9, h_v15⟩ growing hG carrying h_v10 dropping h_v13 h_v14 hinv8 s8 v13 v14
  store_step with ih.eo__24smtx_5ftypeof_5fguard s9 v10 v15 _ _ hinv9 h64 (hG.rem hrem) h_v10 h_v15 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying dropping h_v10 h_v15 hinv9 s9 v10 v15
  case_done hinv10 hG with h_v16 in EoCases.__smtx_typeof.case_143 using

/-- Case 143 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_143_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_143_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_143 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_143 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_143 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_143_eo__24smtx_5ftypeof s a0 = case_143_eo__24smtx_5ftypeof s a0 from by
    unfold try_143_eo__24smtx_5ftypeof case_143_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_143_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_144_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_144_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_144 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_144 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_144 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_144_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eApply.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_144
  store_step with ih.eo__24smtx_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24smtx_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24smtx_5ftypeof_5fapply s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__smtx_typeof.case_144 using

/-- Case 144 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_144_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_144_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_144 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_144 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_144 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_144_eo__24smtx_5ftypeof s a0 = case_144_eo__24smtx_5ftypeof s a0 from by
    unfold try_144_eo__24smtx_5ftypeof case_144_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_144_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_145_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_145_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_145 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_145 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_145 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_145_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eVar.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_145
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s v2 v2 _ _ hinv h64 hrem h_v2 h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 v1 v2
  case_done hinv1 hG with h_v3 in EoCases.__smtx_typeof.case_145 using

/-- Case 145 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_145_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_145_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_145 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_145 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_145 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_145_eo__24smtx_5ftypeof s a0 = case_145_eo__24smtx_5ftypeof s a0 from by
    unfold try_145_eo__24smtx_5ftypeof case_145_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_145_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_146_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_146_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_146 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_146 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_146 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_146_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fsm_2eUConst.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__smtx_typeof.case_146
  store_step with ih.eo__24smtx_5ftypeof_5fguard_5fwf s v2 v2 _ _ hinv h64 hrem h_v2 h_v2 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying dropping h_a0 h_v1 h_v2 v1 v2
  case_done hinv1 hG with h_v3 in EoCases.__smtx_typeof.case_146 using

/-- Case 146 of `$smtx_typeof`, called behind the test of its first pattern. -/
theorem try_146_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_146_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_146 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_146 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_146 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_146_eo__24smtx_5ftypeof s a0 = case_146_eo__24smtx_5ftypeof s a0 from by
    unfold try_146_eo__24smtx_5ftypeof case_146_eo__24smtx_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_146_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0

theorem case_147_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_147_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__smtx_typeof.case_147 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__smtx_typeof.case_147 x_a0 = some (__smtx_typeof y0)
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_147 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_147_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__smtx_typeof.case_147 using

theorem cases_0_0_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_0_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_0 x_a0 = none ∧ EoCases.__smtx_typeof.case_1 x_a0 = none ∧ EoCases.__smtx_typeof.case_2 x_a0 = none ∧ EoCases.__smtx_typeof.case_3 x_a0 = none ∧ EoCases.__smtx_typeof.case_4 x_a0 = none ∧ EoCases.__smtx_typeof.case_5 x_a0 = none ∧ EoCases.__smtx_typeof.case_6 x_a0 = none ∧ EoCases.__smtx_typeof.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_0_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [] ++ [EoCases.__smtx_typeof.case_0 x_a0] ++ [EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using
  group_round_step with try_1_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0] ++ [EoCases.__smtx_typeof.case_1 x_a0] ++ [EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hl_0
  group_round_step with try_2_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0] ++ [EoCases.__smtx_typeof.case_2 x_a0] ++ [EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hl_0 hl_1
  group_round_step with try_3_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0] ++ [EoCases.__smtx_typeof.case_3 x_a0] ++ [EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hl_0 hl_1 hl_2
  group_round_step with try_4_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0] ++ [EoCases.__smtx_typeof.case_4 x_a0] ++ [EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hl_0 hl_1 hl_2 hl_3
  group_round_step with try_5_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0] ++ [EoCases.__smtx_typeof.case_5 x_a0] ++ [EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hl_0 hl_1 hl_2 hl_3 hl_4
  group_round_step with try_6_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0] ++ [EoCases.__smtx_typeof.case_6 x_a0] ++ [EoCases.__smtx_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_round_step with try_7_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0, EoCases.__smtx_typeof.case_7 x_a0] = [EoCases.__smtx_typeof.case_0 x_a0, EoCases.__smtx_typeof.case_1 x_a0, EoCases.__smtx_typeof.case_2 x_a0, EoCases.__smtx_typeof.case_3 x_a0, EoCases.__smtx_typeof.case_4 x_a0, EoCases.__smtx_typeof.case_5 x_a0, EoCases.__smtx_typeof.case_6 x_a0] ++ [EoCases.__smtx_typeof.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_1_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_8 x_a0 = none ∧ EoCases.__smtx_typeof.case_9 x_a0 = none ∧ EoCases.__smtx_typeof.case_10 x_a0 = none ∧ EoCases.__smtx_typeof.case_11 x_a0 = none ∧ EoCases.__smtx_typeof.case_12 x_a0 = none ∧ EoCases.__smtx_typeof.case_13 x_a0 = none ∧ EoCases.__smtx_typeof.case_14 x_a0 = none ∧ EoCases.__smtx_typeof.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_8_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [] ++ [EoCases.__smtx_typeof.case_8 x_a0] ++ [EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using
  group_round_step with try_9_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0] ++ [EoCases.__smtx_typeof.case_9 x_a0] ++ [EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hl_8
  group_round_step with try_10_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0] ++ [EoCases.__smtx_typeof.case_10 x_a0] ++ [EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hl_8 hl_9
  group_round_step with try_11_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0] ++ [EoCases.__smtx_typeof.case_11 x_a0] ++ [EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_11⟩ using hl_8 hl_9 hl_10
  group_round_step with try_12_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0] ++ [EoCases.__smtx_typeof.case_12 x_a0] ++ [EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hl_8 hl_9 hl_10 hl_11
  group_round_step with try_13_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0] ++ [EoCases.__smtx_typeof.case_13 x_a0] ++ [EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hl_8 hl_9 hl_10 hl_11 hl_12
  group_round_step with try_14_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0] ++ [EoCases.__smtx_typeof.case_14 x_a0] ++ [EoCases.__smtx_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_round_step with try_15_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0, EoCases.__smtx_typeof.case_15 x_a0] = [EoCases.__smtx_typeof.case_8 x_a0, EoCases.__smtx_typeof.case_9 x_a0, EoCases.__smtx_typeof.case_10 x_a0, EoCases.__smtx_typeof.case_11 x_a0, EoCases.__smtx_typeof.case_12 x_a0, EoCases.__smtx_typeof.case_13 x_a0, EoCases.__smtx_typeof.case_14 x_a0] ++ [EoCases.__smtx_typeof.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_2_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_2_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_16 x_a0 = none ∧ EoCases.__smtx_typeof.case_17 x_a0 = none ∧ EoCases.__smtx_typeof.case_18 x_a0 = none ∧ EoCases.__smtx_typeof.case_19 x_a0 = none ∧ EoCases.__smtx_typeof.case_20 x_a0 = none ∧ EoCases.__smtx_typeof.case_21 x_a0 = none ∧ EoCases.__smtx_typeof.case_22 x_a0 = none ∧ EoCases.__smtx_typeof.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_16_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [] ++ [EoCases.__smtx_typeof.case_16 x_a0] ++ [EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_16⟩ using
  group_round_step with try_17_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0] ++ [EoCases.__smtx_typeof.case_17 x_a0] ++ [EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_17⟩ using hl_16
  group_round_step with try_18_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0] ++ [EoCases.__smtx_typeof.case_18 x_a0] ++ [EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_18⟩ using hl_16 hl_17
  group_round_step with try_19_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0] ++ [EoCases.__smtx_typeof.case_19 x_a0] ++ [EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_19⟩ using hl_16 hl_17 hl_18
  group_round_step with try_20_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0] ++ [EoCases.__smtx_typeof.case_20 x_a0] ++ [EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_20⟩ using hl_16 hl_17 hl_18 hl_19
  group_round_step with try_21_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0] ++ [EoCases.__smtx_typeof.case_21 x_a0] ++ [EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_21⟩ using hl_16 hl_17 hl_18 hl_19 hl_20
  group_round_step with try_22_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0] ++ [EoCases.__smtx_typeof.case_22 x_a0] ++ [EoCases.__smtx_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_22⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21
  group_round_step with try_23_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0, EoCases.__smtx_typeof.case_23 x_a0] = [EoCases.__smtx_typeof.case_16 x_a0, EoCases.__smtx_typeof.case_17 x_a0, EoCases.__smtx_typeof.case_18 x_a0, EoCases.__smtx_typeof.case_19 x_a0, EoCases.__smtx_typeof.case_20 x_a0, EoCases.__smtx_typeof.case_21 x_a0, EoCases.__smtx_typeof.case_22 x_a0] ++ [EoCases.__smtx_typeof.case_23 x_a0] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22
  group_none hinv8 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩

theorem cases_0_3_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_3_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_24 x_a0 = none ∧ EoCases.__smtx_typeof.case_25 x_a0 = none ∧ EoCases.__smtx_typeof.case_26 x_a0 = none ∧ EoCases.__smtx_typeof.case_27 x_a0 = none ∧ EoCases.__smtx_typeof.case_28 x_a0 = none ∧ EoCases.__smtx_typeof.case_29 x_a0 = none ∧ EoCases.__smtx_typeof.case_30 x_a0 = none ∧ EoCases.__smtx_typeof.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_24_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [] ++ [EoCases.__smtx_typeof.case_24 x_a0] ++ [EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_24⟩ using
  group_round_step with try_25_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0] ++ [EoCases.__smtx_typeof.case_25 x_a0] ++ [EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_25⟩ using hl_24
  group_round_step with try_26_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0] ++ [EoCases.__smtx_typeof.case_26 x_a0] ++ [EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_26⟩ using hl_24 hl_25
  group_round_step with try_27_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0] ++ [EoCases.__smtx_typeof.case_27 x_a0] ++ [EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_27⟩ using hl_24 hl_25 hl_26
  group_round_step with try_28_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0] ++ [EoCases.__smtx_typeof.case_28 x_a0] ++ [EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_28⟩ using hl_24 hl_25 hl_26 hl_27
  group_round_step with try_29_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0] ++ [EoCases.__smtx_typeof.case_29 x_a0] ++ [EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_29⟩ using hl_24 hl_25 hl_26 hl_27 hl_28
  group_round_step with try_30_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0] ++ [EoCases.__smtx_typeof.case_30 x_a0] ++ [EoCases.__smtx_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_30⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29
  group_round_step with try_31_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0, EoCases.__smtx_typeof.case_31 x_a0] = [EoCases.__smtx_typeof.case_24 x_a0, EoCases.__smtx_typeof.case_25 x_a0, EoCases.__smtx_typeof.case_26 x_a0, EoCases.__smtx_typeof.case_27 x_a0, EoCases.__smtx_typeof.case_28 x_a0, EoCases.__smtx_typeof.case_29 x_a0, EoCases.__smtx_typeof.case_30 x_a0] ++ [EoCases.__smtx_typeof.case_31 x_a0] ++ [] from rfl)
    otherwise ⟨hl_31⟩ using hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30
  group_none hinv8 hG with ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

theorem cases_0_4_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_4_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_32 x_a0 = none ∧ EoCases.__smtx_typeof.case_33 x_a0 = none ∧ EoCases.__smtx_typeof.case_34 x_a0 = none ∧ EoCases.__smtx_typeof.case_35 x_a0 = none ∧ EoCases.__smtx_typeof.case_36 x_a0 = none ∧ EoCases.__smtx_typeof.case_37 x_a0 = none ∧ EoCases.__smtx_typeof.case_38 x_a0 = none ∧ EoCases.__smtx_typeof.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_32_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [] ++ [EoCases.__smtx_typeof.case_32 x_a0] ++ [EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_32⟩ using
  group_round_step with try_33_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0] ++ [EoCases.__smtx_typeof.case_33 x_a0] ++ [EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_33⟩ using hl_32
  group_round_step with try_34_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0] ++ [EoCases.__smtx_typeof.case_34 x_a0] ++ [EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_34⟩ using hl_32 hl_33
  group_round_step with try_35_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0] ++ [EoCases.__smtx_typeof.case_35 x_a0] ++ [EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_35⟩ using hl_32 hl_33 hl_34
  group_round_step with try_36_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0] ++ [EoCases.__smtx_typeof.case_36 x_a0] ++ [EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_36⟩ using hl_32 hl_33 hl_34 hl_35
  group_round_step with try_37_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0] ++ [EoCases.__smtx_typeof.case_37 x_a0] ++ [EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_37⟩ using hl_32 hl_33 hl_34 hl_35 hl_36
  group_round_step with try_38_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0] ++ [EoCases.__smtx_typeof.case_38 x_a0] ++ [EoCases.__smtx_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_38⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37
  group_round_step with try_39_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0, EoCases.__smtx_typeof.case_39 x_a0] = [EoCases.__smtx_typeof.case_32 x_a0, EoCases.__smtx_typeof.case_33 x_a0, EoCases.__smtx_typeof.case_34 x_a0, EoCases.__smtx_typeof.case_35 x_a0, EoCases.__smtx_typeof.case_36 x_a0, EoCases.__smtx_typeof.case_37 x_a0, EoCases.__smtx_typeof.case_38 x_a0] ++ [EoCases.__smtx_typeof.case_39 x_a0] ++ [] from rfl)
    otherwise ⟨hl_39⟩ using hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38
  group_none hinv8 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩

theorem cases_0_5_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_5_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_40 x_a0 = none ∧ EoCases.__smtx_typeof.case_41 x_a0 = none ∧ EoCases.__smtx_typeof.case_42 x_a0 = none ∧ EoCases.__smtx_typeof.case_43 x_a0 = none ∧ EoCases.__smtx_typeof.case_44 x_a0 = none ∧ EoCases.__smtx_typeof.case_45 x_a0 = none ∧ EoCases.__smtx_typeof.case_46 x_a0 = none ∧ EoCases.__smtx_typeof.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_40_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [] ++ [EoCases.__smtx_typeof.case_40 x_a0] ++ [EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_40⟩ using
  group_round_step with try_41_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0] ++ [EoCases.__smtx_typeof.case_41 x_a0] ++ [EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_41⟩ using hl_40
  group_round_step with try_42_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0] ++ [EoCases.__smtx_typeof.case_42 x_a0] ++ [EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_42⟩ using hl_40 hl_41
  group_round_step with try_43_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0] ++ [EoCases.__smtx_typeof.case_43 x_a0] ++ [EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_43⟩ using hl_40 hl_41 hl_42
  group_round_step with try_44_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0] ++ [EoCases.__smtx_typeof.case_44 x_a0] ++ [EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_44⟩ using hl_40 hl_41 hl_42 hl_43
  group_round_step with try_45_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0] ++ [EoCases.__smtx_typeof.case_45 x_a0] ++ [EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_45⟩ using hl_40 hl_41 hl_42 hl_43 hl_44
  group_round_step with try_46_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0] ++ [EoCases.__smtx_typeof.case_46 x_a0] ++ [EoCases.__smtx_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_46⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45
  group_round_step with try_47_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0, EoCases.__smtx_typeof.case_47 x_a0] = [EoCases.__smtx_typeof.case_40 x_a0, EoCases.__smtx_typeof.case_41 x_a0, EoCases.__smtx_typeof.case_42 x_a0, EoCases.__smtx_typeof.case_43 x_a0, EoCases.__smtx_typeof.case_44 x_a0, EoCases.__smtx_typeof.case_45 x_a0, EoCases.__smtx_typeof.case_46 x_a0] ++ [EoCases.__smtx_typeof.case_47 x_a0] ++ [] from rfl)
    otherwise ⟨hl_47⟩ using hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46
  group_none hinv8 hG with ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

theorem cases_0_6_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_6_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_48 x_a0 = none ∧ EoCases.__smtx_typeof.case_49 x_a0 = none ∧ EoCases.__smtx_typeof.case_50 x_a0 = none ∧ EoCases.__smtx_typeof.case_51 x_a0 = none ∧ EoCases.__smtx_typeof.case_52 x_a0 = none ∧ EoCases.__smtx_typeof.case_53 x_a0 = none ∧ EoCases.__smtx_typeof.case_54 x_a0 = none ∧ EoCases.__smtx_typeof.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_48_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [] ++ [EoCases.__smtx_typeof.case_48 x_a0] ++ [EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_48⟩ using
  group_round_step with try_49_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0] ++ [EoCases.__smtx_typeof.case_49 x_a0] ++ [EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_49⟩ using hl_48
  group_round_step with try_50_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0] ++ [EoCases.__smtx_typeof.case_50 x_a0] ++ [EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_50⟩ using hl_48 hl_49
  group_round_step with try_51_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0] ++ [EoCases.__smtx_typeof.case_51 x_a0] ++ [EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_51⟩ using hl_48 hl_49 hl_50
  group_round_step with try_52_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0] ++ [EoCases.__smtx_typeof.case_52 x_a0] ++ [EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_52⟩ using hl_48 hl_49 hl_50 hl_51
  group_round_step with try_53_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0] ++ [EoCases.__smtx_typeof.case_53 x_a0] ++ [EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_53⟩ using hl_48 hl_49 hl_50 hl_51 hl_52
  group_round_step with try_54_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0] ++ [EoCases.__smtx_typeof.case_54 x_a0] ++ [EoCases.__smtx_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_54⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53
  group_round_step with try_55_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0, EoCases.__smtx_typeof.case_55 x_a0] = [EoCases.__smtx_typeof.case_48 x_a0, EoCases.__smtx_typeof.case_49 x_a0, EoCases.__smtx_typeof.case_50 x_a0, EoCases.__smtx_typeof.case_51 x_a0, EoCases.__smtx_typeof.case_52 x_a0, EoCases.__smtx_typeof.case_53 x_a0, EoCases.__smtx_typeof.case_54 x_a0] ++ [EoCases.__smtx_typeof.case_55 x_a0] ++ [] from rfl)
    otherwise ⟨hl_55⟩ using hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54
  group_none hinv8 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩

theorem cases_0_7_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_7_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_56 x_a0 = none ∧ EoCases.__smtx_typeof.case_57 x_a0 = none ∧ EoCases.__smtx_typeof.case_58 x_a0 = none ∧ EoCases.__smtx_typeof.case_59 x_a0 = none ∧ EoCases.__smtx_typeof.case_60 x_a0 = none ∧ EoCases.__smtx_typeof.case_61 x_a0 = none ∧ EoCases.__smtx_typeof.case_62 x_a0 = none ∧ EoCases.__smtx_typeof.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_7_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_56_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [] ++ [EoCases.__smtx_typeof.case_56 x_a0] ++ [EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_56⟩ using
  group_round_step with try_57_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0] ++ [EoCases.__smtx_typeof.case_57 x_a0] ++ [EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_57⟩ using hl_56
  group_round_step with try_58_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0] ++ [EoCases.__smtx_typeof.case_58 x_a0] ++ [EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_58⟩ using hl_56 hl_57
  group_round_step with try_59_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0] ++ [EoCases.__smtx_typeof.case_59 x_a0] ++ [EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_59⟩ using hl_56 hl_57 hl_58
  group_round_step with try_60_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0] ++ [EoCases.__smtx_typeof.case_60 x_a0] ++ [EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_60⟩ using hl_56 hl_57 hl_58 hl_59
  group_round_step with try_61_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0] ++ [EoCases.__smtx_typeof.case_61 x_a0] ++ [EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_61⟩ using hl_56 hl_57 hl_58 hl_59 hl_60
  group_round_step with try_62_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0] ++ [EoCases.__smtx_typeof.case_62 x_a0] ++ [EoCases.__smtx_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_62⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61
  group_round_step with try_63_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0, EoCases.__smtx_typeof.case_63 x_a0] = [EoCases.__smtx_typeof.case_56 x_a0, EoCases.__smtx_typeof.case_57 x_a0, EoCases.__smtx_typeof.case_58 x_a0, EoCases.__smtx_typeof.case_59 x_a0, EoCases.__smtx_typeof.case_60 x_a0, EoCases.__smtx_typeof.case_61 x_a0, EoCases.__smtx_typeof.case_62 x_a0] ++ [EoCases.__smtx_typeof.case_63 x_a0] ++ [] from rfl)
    otherwise ⟨hl_63⟩ using hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62
  group_none hinv8 hG with ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_0_8_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_8_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_64 x_a0 = none ∧ EoCases.__smtx_typeof.case_65 x_a0 = none ∧ EoCases.__smtx_typeof.case_66 x_a0 = none ∧ EoCases.__smtx_typeof.case_67 x_a0 = none ∧ EoCases.__smtx_typeof.case_68 x_a0 = none ∧ EoCases.__smtx_typeof.case_69 x_a0 = none ∧ EoCases.__smtx_typeof.case_70 x_a0 = none ∧ EoCases.__smtx_typeof.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_8_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_64_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [] ++ [EoCases.__smtx_typeof.case_64 x_a0] ++ [EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_64⟩ using
  group_round_step with try_65_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0] ++ [EoCases.__smtx_typeof.case_65 x_a0] ++ [EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_65⟩ using hl_64
  group_round_step with try_66_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0] ++ [EoCases.__smtx_typeof.case_66 x_a0] ++ [EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_66⟩ using hl_64 hl_65
  group_round_step with try_67_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0] ++ [EoCases.__smtx_typeof.case_67 x_a0] ++ [EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_67⟩ using hl_64 hl_65 hl_66
  group_round_step with try_68_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0] ++ [EoCases.__smtx_typeof.case_68 x_a0] ++ [EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_68⟩ using hl_64 hl_65 hl_66 hl_67
  group_round_step with try_69_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0] ++ [EoCases.__smtx_typeof.case_69 x_a0] ++ [EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_69⟩ using hl_64 hl_65 hl_66 hl_67 hl_68
  group_round_step with try_70_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0] ++ [EoCases.__smtx_typeof.case_70 x_a0] ++ [EoCases.__smtx_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_70⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69
  group_round_step with try_71_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0, EoCases.__smtx_typeof.case_71 x_a0] = [EoCases.__smtx_typeof.case_64 x_a0, EoCases.__smtx_typeof.case_65 x_a0, EoCases.__smtx_typeof.case_66 x_a0, EoCases.__smtx_typeof.case_67 x_a0, EoCases.__smtx_typeof.case_68 x_a0, EoCases.__smtx_typeof.case_69 x_a0, EoCases.__smtx_typeof.case_70 x_a0] ++ [EoCases.__smtx_typeof.case_71 x_a0] ++ [] from rfl)
    otherwise ⟨hl_71⟩ using hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70
  group_none hinv8 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71⟩

theorem cases_0_9_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_9_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_72 x_a0 = none ∧ EoCases.__smtx_typeof.case_73 x_a0 = none ∧ EoCases.__smtx_typeof.case_74 x_a0 = none ∧ EoCases.__smtx_typeof.case_75 x_a0 = none ∧ EoCases.__smtx_typeof.case_76 x_a0 = none ∧ EoCases.__smtx_typeof.case_77 x_a0 = none ∧ EoCases.__smtx_typeof.case_78 x_a0 = none ∧ EoCases.__smtx_typeof.case_79 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_9_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_72_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [] ++ [EoCases.__smtx_typeof.case_72 x_a0] ++ [EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_72⟩ using
  group_round_step with try_73_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0] ++ [EoCases.__smtx_typeof.case_73 x_a0] ++ [EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_73⟩ using hl_72
  group_round_step with try_74_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0] ++ [EoCases.__smtx_typeof.case_74 x_a0] ++ [EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_74⟩ using hl_72 hl_73
  group_round_step with try_75_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0] ++ [EoCases.__smtx_typeof.case_75 x_a0] ++ [EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_75⟩ using hl_72 hl_73 hl_74
  group_round_step with try_76_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0] ++ [EoCases.__smtx_typeof.case_76 x_a0] ++ [EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_76⟩ using hl_72 hl_73 hl_74 hl_75
  group_round_step with try_77_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0] ++ [EoCases.__smtx_typeof.case_77 x_a0] ++ [EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_77⟩ using hl_72 hl_73 hl_74 hl_75 hl_76
  group_round_step with try_78_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0] ++ [EoCases.__smtx_typeof.case_78 x_a0] ++ [EoCases.__smtx_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_78⟩ using hl_72 hl_73 hl_74 hl_75 hl_76 hl_77
  group_round_step with try_79_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0, EoCases.__smtx_typeof.case_79 x_a0] = [EoCases.__smtx_typeof.case_72 x_a0, EoCases.__smtx_typeof.case_73 x_a0, EoCases.__smtx_typeof.case_74 x_a0, EoCases.__smtx_typeof.case_75 x_a0, EoCases.__smtx_typeof.case_76 x_a0, EoCases.__smtx_typeof.case_77 x_a0, EoCases.__smtx_typeof.case_78 x_a0] ++ [EoCases.__smtx_typeof.case_79 x_a0] ++ [] from rfl)
    otherwise ⟨hl_79⟩ using hl_72 hl_73 hl_74 hl_75 hl_76 hl_77 hl_78
  group_none hinv8 hG with ⟨hl_72, hl_73, hl_74, hl_75, hl_76, hl_77, hl_78, hl_79⟩

theorem cases_0_10_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_10_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_80 x_a0 = none ∧ EoCases.__smtx_typeof.case_81 x_a0 = none ∧ EoCases.__smtx_typeof.case_82 x_a0 = none ∧ EoCases.__smtx_typeof.case_83 x_a0 = none ∧ EoCases.__smtx_typeof.case_84 x_a0 = none ∧ EoCases.__smtx_typeof.case_85 x_a0 = none ∧ EoCases.__smtx_typeof.case_86 x_a0 = none ∧ EoCases.__smtx_typeof.case_87 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_10_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_80_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [] ++ [EoCases.__smtx_typeof.case_80 x_a0] ++ [EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_80⟩ using
  group_round_step with try_81_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0] ++ [EoCases.__smtx_typeof.case_81 x_a0] ++ [EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_81⟩ using hl_80
  group_round_step with try_82_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0] ++ [EoCases.__smtx_typeof.case_82 x_a0] ++ [EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_82⟩ using hl_80 hl_81
  group_round_step with try_83_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0] ++ [EoCases.__smtx_typeof.case_83 x_a0] ++ [EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_83⟩ using hl_80 hl_81 hl_82
  group_round_step with try_84_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0] ++ [EoCases.__smtx_typeof.case_84 x_a0] ++ [EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_84⟩ using hl_80 hl_81 hl_82 hl_83
  group_round_step with try_85_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0] ++ [EoCases.__smtx_typeof.case_85 x_a0] ++ [EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_85⟩ using hl_80 hl_81 hl_82 hl_83 hl_84
  group_round_step with try_86_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0] ++ [EoCases.__smtx_typeof.case_86 x_a0] ++ [EoCases.__smtx_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_86⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85
  group_round_step with try_87_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0, EoCases.__smtx_typeof.case_87 x_a0] = [EoCases.__smtx_typeof.case_80 x_a0, EoCases.__smtx_typeof.case_81 x_a0, EoCases.__smtx_typeof.case_82 x_a0, EoCases.__smtx_typeof.case_83 x_a0, EoCases.__smtx_typeof.case_84 x_a0, EoCases.__smtx_typeof.case_85 x_a0, EoCases.__smtx_typeof.case_86 x_a0] ++ [EoCases.__smtx_typeof.case_87 x_a0] ++ [] from rfl)
    otherwise ⟨hl_87⟩ using hl_80 hl_81 hl_82 hl_83 hl_84 hl_85 hl_86
  group_none hinv8 hG with ⟨hl_80, hl_81, hl_82, hl_83, hl_84, hl_85, hl_86, hl_87⟩

theorem cases_0_11_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_11_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_88 x_a0 = none ∧ EoCases.__smtx_typeof.case_89 x_a0 = none ∧ EoCases.__smtx_typeof.case_90 x_a0 = none ∧ EoCases.__smtx_typeof.case_91 x_a0 = none ∧ EoCases.__smtx_typeof.case_92 x_a0 = none ∧ EoCases.__smtx_typeof.case_93 x_a0 = none ∧ EoCases.__smtx_typeof.case_94 x_a0 = none ∧ EoCases.__smtx_typeof.case_95 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_11_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_88_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [] ++ [EoCases.__smtx_typeof.case_88 x_a0] ++ [EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_88⟩ using
  group_round_step with try_89_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0] ++ [EoCases.__smtx_typeof.case_89 x_a0] ++ [EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_89⟩ using hl_88
  group_round_step with try_90_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0] ++ [EoCases.__smtx_typeof.case_90 x_a0] ++ [EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_90⟩ using hl_88 hl_89
  group_round_step with try_91_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0] ++ [EoCases.__smtx_typeof.case_91 x_a0] ++ [EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_91⟩ using hl_88 hl_89 hl_90
  group_round_step with try_92_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0] ++ [EoCases.__smtx_typeof.case_92 x_a0] ++ [EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_92⟩ using hl_88 hl_89 hl_90 hl_91
  group_round_step with try_93_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0] ++ [EoCases.__smtx_typeof.case_93 x_a0] ++ [EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_93⟩ using hl_88 hl_89 hl_90 hl_91 hl_92
  group_round_step with try_94_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0] ++ [EoCases.__smtx_typeof.case_94 x_a0] ++ [EoCases.__smtx_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_94⟩ using hl_88 hl_89 hl_90 hl_91 hl_92 hl_93
  group_round_step with try_95_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0, EoCases.__smtx_typeof.case_95 x_a0] = [EoCases.__smtx_typeof.case_88 x_a0, EoCases.__smtx_typeof.case_89 x_a0, EoCases.__smtx_typeof.case_90 x_a0, EoCases.__smtx_typeof.case_91 x_a0, EoCases.__smtx_typeof.case_92 x_a0, EoCases.__smtx_typeof.case_93 x_a0, EoCases.__smtx_typeof.case_94 x_a0] ++ [EoCases.__smtx_typeof.case_95 x_a0] ++ [] from rfl)
    otherwise ⟨hl_95⟩ using hl_88 hl_89 hl_90 hl_91 hl_92 hl_93 hl_94
  group_none hinv8 hG with ⟨hl_88, hl_89, hl_90, hl_91, hl_92, hl_93, hl_94, hl_95⟩

theorem cases_0_12_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_12_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_96 x_a0 = none ∧ EoCases.__smtx_typeof.case_97 x_a0 = none ∧ EoCases.__smtx_typeof.case_98 x_a0 = none ∧ EoCases.__smtx_typeof.case_99 x_a0 = none ∧ EoCases.__smtx_typeof.case_100 x_a0 = none ∧ EoCases.__smtx_typeof.case_101 x_a0 = none ∧ EoCases.__smtx_typeof.case_102 x_a0 = none ∧ EoCases.__smtx_typeof.case_103 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_12_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_96_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [] ++ [EoCases.__smtx_typeof.case_96 x_a0] ++ [EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_96⟩ using
  group_round_step with try_97_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0] ++ [EoCases.__smtx_typeof.case_97 x_a0] ++ [EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_97⟩ using hl_96
  group_round_step with try_98_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0] ++ [EoCases.__smtx_typeof.case_98 x_a0] ++ [EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_98⟩ using hl_96 hl_97
  group_round_step with try_99_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0] ++ [EoCases.__smtx_typeof.case_99 x_a0] ++ [EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_99⟩ using hl_96 hl_97 hl_98
  group_round_step with try_100_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0] ++ [EoCases.__smtx_typeof.case_100 x_a0] ++ [EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_100⟩ using hl_96 hl_97 hl_98 hl_99
  group_round_step with try_101_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0] ++ [EoCases.__smtx_typeof.case_101 x_a0] ++ [EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_101⟩ using hl_96 hl_97 hl_98 hl_99 hl_100
  group_round_step with try_102_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0] ++ [EoCases.__smtx_typeof.case_102 x_a0] ++ [EoCases.__smtx_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_102⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101
  group_round_step with try_103_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0, EoCases.__smtx_typeof.case_103 x_a0] = [EoCases.__smtx_typeof.case_96 x_a0, EoCases.__smtx_typeof.case_97 x_a0, EoCases.__smtx_typeof.case_98 x_a0, EoCases.__smtx_typeof.case_99 x_a0, EoCases.__smtx_typeof.case_100 x_a0, EoCases.__smtx_typeof.case_101 x_a0, EoCases.__smtx_typeof.case_102 x_a0] ++ [EoCases.__smtx_typeof.case_103 x_a0] ++ [] from rfl)
    otherwise ⟨hl_103⟩ using hl_96 hl_97 hl_98 hl_99 hl_100 hl_101 hl_102
  group_none hinv8 hG with ⟨hl_96, hl_97, hl_98, hl_99, hl_100, hl_101, hl_102, hl_103⟩

theorem cases_0_13_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_13_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_104 x_a0 = none ∧ EoCases.__smtx_typeof.case_105 x_a0 = none ∧ EoCases.__smtx_typeof.case_106 x_a0 = none ∧ EoCases.__smtx_typeof.case_107 x_a0 = none ∧ EoCases.__smtx_typeof.case_108 x_a0 = none ∧ EoCases.__smtx_typeof.case_109 x_a0 = none ∧ EoCases.__smtx_typeof.case_110 x_a0 = none ∧ EoCases.__smtx_typeof.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_13_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_104_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [] ++ [EoCases.__smtx_typeof.case_104 x_a0] ++ [EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_104⟩ using
  group_round_step with try_105_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0] ++ [EoCases.__smtx_typeof.case_105 x_a0] ++ [EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_105⟩ using hl_104
  group_round_step with try_106_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0] ++ [EoCases.__smtx_typeof.case_106 x_a0] ++ [EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_106⟩ using hl_104 hl_105
  group_round_step with try_107_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0] ++ [EoCases.__smtx_typeof.case_107 x_a0] ++ [EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_107⟩ using hl_104 hl_105 hl_106
  group_round_step with try_108_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0] ++ [EoCases.__smtx_typeof.case_108 x_a0] ++ [EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_108⟩ using hl_104 hl_105 hl_106 hl_107
  group_round_step with try_109_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0] ++ [EoCases.__smtx_typeof.case_109 x_a0] ++ [EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_109⟩ using hl_104 hl_105 hl_106 hl_107 hl_108
  group_round_step with try_110_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0] ++ [EoCases.__smtx_typeof.case_110 x_a0] ++ [EoCases.__smtx_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_110⟩ using hl_104 hl_105 hl_106 hl_107 hl_108 hl_109
  group_round_step with try_111_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0, EoCases.__smtx_typeof.case_111 x_a0] = [EoCases.__smtx_typeof.case_104 x_a0, EoCases.__smtx_typeof.case_105 x_a0, EoCases.__smtx_typeof.case_106 x_a0, EoCases.__smtx_typeof.case_107 x_a0, EoCases.__smtx_typeof.case_108 x_a0, EoCases.__smtx_typeof.case_109 x_a0, EoCases.__smtx_typeof.case_110 x_a0] ++ [EoCases.__smtx_typeof.case_111 x_a0] ++ [] from rfl)
    otherwise ⟨hl_111⟩ using hl_104 hl_105 hl_106 hl_107 hl_108 hl_109 hl_110
  group_none hinv8 hG with ⟨hl_104, hl_105, hl_106, hl_107, hl_108, hl_109, hl_110, hl_111⟩

theorem cases_0_14_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_14_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_112 x_a0 = none ∧ EoCases.__smtx_typeof.case_113 x_a0 = none ∧ EoCases.__smtx_typeof.case_114 x_a0 = none ∧ EoCases.__smtx_typeof.case_115 x_a0 = none ∧ EoCases.__smtx_typeof.case_116 x_a0 = none ∧ EoCases.__smtx_typeof.case_117 x_a0 = none ∧ EoCases.__smtx_typeof.case_118 x_a0 = none ∧ EoCases.__smtx_typeof.case_119 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_14_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_112_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [] ++ [EoCases.__smtx_typeof.case_112 x_a0] ++ [EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_112⟩ using
  group_round_step with try_113_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0] ++ [EoCases.__smtx_typeof.case_113 x_a0] ++ [EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_113⟩ using hl_112
  group_round_step with try_114_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0] ++ [EoCases.__smtx_typeof.case_114 x_a0] ++ [EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_114⟩ using hl_112 hl_113
  group_round_step with try_115_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0] ++ [EoCases.__smtx_typeof.case_115 x_a0] ++ [EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_115⟩ using hl_112 hl_113 hl_114
  group_round_step with try_116_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0] ++ [EoCases.__smtx_typeof.case_116 x_a0] ++ [EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_116⟩ using hl_112 hl_113 hl_114 hl_115
  group_round_step with try_117_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0] ++ [EoCases.__smtx_typeof.case_117 x_a0] ++ [EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_117⟩ using hl_112 hl_113 hl_114 hl_115 hl_116
  group_round_step with try_118_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0] ++ [EoCases.__smtx_typeof.case_118 x_a0] ++ [EoCases.__smtx_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_118⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117
  group_round_step with try_119_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0, EoCases.__smtx_typeof.case_119 x_a0] = [EoCases.__smtx_typeof.case_112 x_a0, EoCases.__smtx_typeof.case_113 x_a0, EoCases.__smtx_typeof.case_114 x_a0, EoCases.__smtx_typeof.case_115 x_a0, EoCases.__smtx_typeof.case_116 x_a0, EoCases.__smtx_typeof.case_117 x_a0, EoCases.__smtx_typeof.case_118 x_a0] ++ [EoCases.__smtx_typeof.case_119 x_a0] ++ [] from rfl)
    otherwise ⟨hl_119⟩ using hl_112 hl_113 hl_114 hl_115 hl_116 hl_117 hl_118
  group_none hinv8 hG with ⟨hl_112, hl_113, hl_114, hl_115, hl_116, hl_117, hl_118, hl_119⟩

theorem cases_0_15_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_15_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_120 x_a0 = none ∧ EoCases.__smtx_typeof.case_121 x_a0 = none ∧ EoCases.__smtx_typeof.case_122 x_a0 = none ∧ EoCases.__smtx_typeof.case_123 x_a0 = none ∧ EoCases.__smtx_typeof.case_124 x_a0 = none ∧ EoCases.__smtx_typeof.case_125 x_a0 = none ∧ EoCases.__smtx_typeof.case_126 x_a0 = none ∧ EoCases.__smtx_typeof.case_127 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_15_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_120_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [] ++ [EoCases.__smtx_typeof.case_120 x_a0] ++ [EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_120⟩ using
  group_round_step with try_121_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0] ++ [EoCases.__smtx_typeof.case_121 x_a0] ++ [EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_121⟩ using hl_120
  group_round_step with try_122_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0] ++ [EoCases.__smtx_typeof.case_122 x_a0] ++ [EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_122⟩ using hl_120 hl_121
  group_round_step with try_123_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0] ++ [EoCases.__smtx_typeof.case_123 x_a0] ++ [EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_123⟩ using hl_120 hl_121 hl_122
  group_round_step with try_124_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0] ++ [EoCases.__smtx_typeof.case_124 x_a0] ++ [EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_124⟩ using hl_120 hl_121 hl_122 hl_123
  group_round_step with try_125_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0] ++ [EoCases.__smtx_typeof.case_125 x_a0] ++ [EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_125⟩ using hl_120 hl_121 hl_122 hl_123 hl_124
  group_round_step with try_126_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0] ++ [EoCases.__smtx_typeof.case_126 x_a0] ++ [EoCases.__smtx_typeof.case_127 x_a0] from rfl)
    otherwise ⟨hl_126⟩ using hl_120 hl_121 hl_122 hl_123 hl_124 hl_125
  group_round_step with try_127_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0, EoCases.__smtx_typeof.case_127 x_a0] = [EoCases.__smtx_typeof.case_120 x_a0, EoCases.__smtx_typeof.case_121 x_a0, EoCases.__smtx_typeof.case_122 x_a0, EoCases.__smtx_typeof.case_123 x_a0, EoCases.__smtx_typeof.case_124 x_a0, EoCases.__smtx_typeof.case_125 x_a0, EoCases.__smtx_typeof.case_126 x_a0] ++ [EoCases.__smtx_typeof.case_127 x_a0] ++ [] from rfl)
    otherwise ⟨hl_127⟩ using hl_120 hl_121 hl_122 hl_123 hl_124 hl_125 hl_126
  group_none hinv8 hG with ⟨hl_120, hl_121, hl_122, hl_123, hl_124, hl_125, hl_126, hl_127⟩

theorem cases_0_16_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_16_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_128 x_a0 = none ∧ EoCases.__smtx_typeof.case_129 x_a0 = none ∧ EoCases.__smtx_typeof.case_130 x_a0 = none ∧ EoCases.__smtx_typeof.case_131 x_a0 = none ∧ EoCases.__smtx_typeof.case_132 x_a0 = none ∧ EoCases.__smtx_typeof.case_133 x_a0 = none ∧ EoCases.__smtx_typeof.case_134 x_a0 = none ∧ EoCases.__smtx_typeof.case_135 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_16_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_128_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [] ++ [EoCases.__smtx_typeof.case_128 x_a0] ++ [EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_128⟩ using
  group_round_step with try_129_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0] ++ [EoCases.__smtx_typeof.case_129 x_a0] ++ [EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_129⟩ using hl_128
  group_round_step with try_130_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0] ++ [EoCases.__smtx_typeof.case_130 x_a0] ++ [EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_130⟩ using hl_128 hl_129
  group_round_step with try_131_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0] ++ [EoCases.__smtx_typeof.case_131 x_a0] ++ [EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_131⟩ using hl_128 hl_129 hl_130
  group_round_step with try_132_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0] ++ [EoCases.__smtx_typeof.case_132 x_a0] ++ [EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_132⟩ using hl_128 hl_129 hl_130 hl_131
  group_round_step with try_133_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0] ++ [EoCases.__smtx_typeof.case_133 x_a0] ++ [EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_133⟩ using hl_128 hl_129 hl_130 hl_131 hl_132
  group_round_step with try_134_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0] ++ [EoCases.__smtx_typeof.case_134 x_a0] ++ [EoCases.__smtx_typeof.case_135 x_a0] from rfl)
    otherwise ⟨hl_134⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133
  group_round_step with try_135_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0, EoCases.__smtx_typeof.case_135 x_a0] = [EoCases.__smtx_typeof.case_128 x_a0, EoCases.__smtx_typeof.case_129 x_a0, EoCases.__smtx_typeof.case_130 x_a0, EoCases.__smtx_typeof.case_131 x_a0, EoCases.__smtx_typeof.case_132 x_a0, EoCases.__smtx_typeof.case_133 x_a0, EoCases.__smtx_typeof.case_134 x_a0] ++ [EoCases.__smtx_typeof.case_135 x_a0] ++ [] from rfl)
    otherwise ⟨hl_135⟩ using hl_128 hl_129 hl_130 hl_131 hl_132 hl_133 hl_134
  group_none hinv8 hG with ⟨hl_128, hl_129, hl_130, hl_131, hl_132, hl_133, hl_134, hl_135⟩

theorem cases_0_17_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_17_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_136 x_a0 = none ∧ EoCases.__smtx_typeof.case_137 x_a0 = none ∧ EoCases.__smtx_typeof.case_138 x_a0 = none ∧ EoCases.__smtx_typeof.case_139 x_a0 = none ∧ EoCases.__smtx_typeof.case_140 x_a0 = none ∧ EoCases.__smtx_typeof.case_141 x_a0 = none ∧ EoCases.__smtx_typeof.case_142 x_a0 = none ∧ EoCases.__smtx_typeof.case_143 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_17_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_136_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [] ++ [EoCases.__smtx_typeof.case_136 x_a0] ++ [EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_136⟩ using
  group_round_step with try_137_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0] ++ [EoCases.__smtx_typeof.case_137 x_a0] ++ [EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_137⟩ using hl_136
  group_round_step with try_138_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0] ++ [EoCases.__smtx_typeof.case_138 x_a0] ++ [EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_138⟩ using hl_136 hl_137
  group_round_step with try_139_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0] ++ [EoCases.__smtx_typeof.case_139 x_a0] ++ [EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_139⟩ using hl_136 hl_137 hl_138
  group_round_step with try_140_eo__24smtx_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0] ++ [EoCases.__smtx_typeof.case_140 x_a0] ++ [EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_140⟩ using hl_136 hl_137 hl_138 hl_139
  group_round_step with try_141_eo__24smtx_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0] ++ [EoCases.__smtx_typeof.case_141 x_a0] ++ [EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_141⟩ using hl_136 hl_137 hl_138 hl_139 hl_140
  group_round_step with try_142_eo__24smtx_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0] ++ [EoCases.__smtx_typeof.case_142 x_a0] ++ [EoCases.__smtx_typeof.case_143 x_a0] from rfl)
    otherwise ⟨hl_142⟩ using hl_136 hl_137 hl_138 hl_139 hl_140 hl_141
  group_round_step with try_143_eo__24smtx_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0, EoCases.__smtx_typeof.case_143 x_a0] = [EoCases.__smtx_typeof.case_136 x_a0, EoCases.__smtx_typeof.case_137 x_a0, EoCases.__smtx_typeof.case_138 x_a0, EoCases.__smtx_typeof.case_139 x_a0, EoCases.__smtx_typeof.case_140 x_a0, EoCases.__smtx_typeof.case_141 x_a0, EoCases.__smtx_typeof.case_142 x_a0] ++ [EoCases.__smtx_typeof.case_143 x_a0] ++ [] from rfl)
    otherwise ⟨hl_143⟩ using hl_136 hl_137 hl_138 hl_139 hl_140 hl_141 hl_142
  group_none hinv8 hG with ⟨hl_136, hl_137, hl_138, hl_139, hl_140, hl_141, hl_142, hl_143⟩

theorem cases_0_18_eo__24smtx_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    cases_0_18_eo__24smtx_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] d = __smtx_typeof y0
      | core.result.Result.Ok none => EoCases.__smtx_typeof.case_144 x_a0 = none ∧ EoCases.__smtx_typeof.case_145 x_a0 = none ∧ EoCases.__smtx_typeof.case_146 x_a0 = none ∧ EoCases.__smtx_typeof.case_147 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_18_eo__24smtx_5ftypeof
  have hG := Store.Grows.refl s
  group_round_step with try_144_eo__24smtx_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] = [] ++ [EoCases.__smtx_typeof.case_144 x_a0] ++ [EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] from rfl)
    otherwise ⟨hl_144⟩ using
  group_round_step with try_145_eo__24smtx_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] = [EoCases.__smtx_typeof.case_144 x_a0] ++ [EoCases.__smtx_typeof.case_145 x_a0] ++ [EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] from rfl)
    otherwise ⟨hl_145⟩ using hl_144
  group_round_step with try_146_eo__24smtx_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] = [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0] ++ [EoCases.__smtx_typeof.case_146 x_a0] ++ [EoCases.__smtx_typeof.case_147 x_a0] from rfl)
    otherwise ⟨hl_146⟩ using hl_144 hl_145
  group_round_step with case_147_eo__24smtx_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0, EoCases.__smtx_typeof.case_147 x_a0] = [EoCases.__smtx_typeof.case_144 x_a0, EoCases.__smtx_typeof.case_145 x_a0, EoCases.__smtx_typeof.case_146 x_a0] ++ [EoCases.__smtx_typeof.case_147 x_a0] ++ [] from rfl)
    otherwise ⟨hl_147⟩ using hl_144 hl_145 hl_146
  group_none hinv4 hG with ⟨hl_144, hl_145, hl_146, hl_147⟩

end pathos_compiled_checker
