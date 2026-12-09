module
public import $PROOFS$.Head
public import $PROOFS$.Part55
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

theorem case_126_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_126_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_126 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_126 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_126_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_126
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_126
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_126
  store_step with CtorSpec.eo_str_2eupdate.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_126
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eupdate s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_126 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 126 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_126_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_126_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_126 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_126 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_126_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eupdate as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_update) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_126
  · simp only [ite_true]
    exact case_126_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_127_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_127_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_127 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_127 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_127_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_127
  store_step with CtorSpec.eo_str_2eto_5flower.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_127
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5flower s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_127 using hn_a0 hn_v1 hn_v2

/-- Case 127 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_127_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_127_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_127 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_127 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_127_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5flower as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_lower) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_127
  · simp only [ite_true]
    exact case_127_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_128_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_128_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_128 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_128 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_128_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_128
  store_step with CtorSpec.eo_str_2eto_5fupper.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_128
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5flower s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_128 using hn_a0 hn_v1 hn_v2

/-- Case 128 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_128_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_128_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_128 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_128 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_128_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fupper as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_upper) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_128
  · simp only [ite_true]
    exact case_128_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_129_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_129_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_129 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_129 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_129_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_129
  store_step with CtorSpec.eo_str_2eto_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_129
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5fcode s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_129 using hn_a0 hn_v1 hn_v2

/-- Case 129 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_129_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_129_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_129 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_129 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_129_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_129
  · simp only [ite_true]
    exact case_129_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_130_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_130_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_130 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_130 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_130_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_130
  store_step with CtorSpec.eo_str_2efrom_5fcode.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_130
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2efrom_5fcode s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_130 using hn_a0 hn_v1 hn_v2

/-- Case 130 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_130_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_130_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_130 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_130 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_130_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fcode as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_code) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_130
  · simp only [ite_true]
    exact case_130_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_131_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_131_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_131 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_131 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_131_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_131
  store_step with CtorSpec.eo_str_2eis_5fdigit.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_131
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eis_5fdigit s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_131 using hn_a0 hn_v1 hn_v2

/-- Case 131 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_131_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_131_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_131 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_131 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_131_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eis_5fdigit as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_is_digit) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_131
  · simp only [ite_true]
    exact case_131_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_132_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_132_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_132 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_132 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_132_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_132
  store_step with CtorSpec.eo_str_2eto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_132
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5fcode s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_132 using hn_a0 hn_v1 hn_v2

/-- Case 132 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_132_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_132_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_132 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_132 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_132_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_132
  · simp only [ite_true]
    exact case_132_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_133_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_133_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_133 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_133 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_133_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_133
  store_step with CtorSpec.eo_str_2efrom_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_133
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2efrom_5fcode s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_133 using hn_a0 hn_v1 hn_v2

/-- Case 133 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_133_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_133_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_133 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_133 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_133_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2efrom_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_from_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_133
  · simp only [ite_true]
    exact case_133_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_134_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_134_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_134 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_134 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_134_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_134
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_134
  store_step with CtorSpec.eo_str_2e_3c.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_134
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2e_3c s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_134 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 134 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_134_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_134_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_134 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_134 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_134_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_lt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_134
  · simp only [ite_true]
    exact case_134_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_135_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_135_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_135 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_135 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_135_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_135
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_135
  store_step with CtorSpec.eo_str_2e_3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_135
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2e_3c s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_135 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 135 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_135_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_135_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_135 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_135 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_135_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2e_3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_135
  · simp only [ite_true]
    exact case_135_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_136_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_136_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_136 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_136 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_136_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_136
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_136
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_136
  store_step with CtorSpec.eo_str_2ereplace_5fall.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_136
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2ereplace s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_136 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 136 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_136_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_136_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_136 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_136 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_136_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace_5fall as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace_all) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_136
  · simp only [ite_true]
    exact case_136_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_137_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_137_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_137 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_137 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_137_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_137
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_137
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_137
  store_step with CtorSpec.eo_str_2ereplace_5fre.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_137
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2ereplace_5fre s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_137 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 137 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_137_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_137_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_137 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_137 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_137_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace_re) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_137
  · simp only [ite_true]
    exact case_137_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_138_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_138_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_138 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_138 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_138_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_138
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_138
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_138
  store_step with CtorSpec.eo_str_2ereplace_5fre_5fall.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_138
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2ereplace_5fre s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_138 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 138 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_138_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_138_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_138 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_138 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_138_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2ereplace_5fre_5fall as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_replace_re_all) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_138
  · simp only [ite_true]
    exact case_138_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_139_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_139_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_139 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_139 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_139_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_139
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_139
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_139
  store_step with CtorSpec.eo_str_2eindexof_5fre.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_139
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eindexof_5fre s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_139 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

/-- Case 139 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_139_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_139_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_139 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_139 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_139_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo_str_2eindexof_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_indexof_re) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_139
  · simp only [ite_true]
    exact case_139_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_140_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_140_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_140 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_140 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_140_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eallchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_140
  store_step with CtorSpec.eo_RegLan.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_140 using hn_a0

/-- Case 140 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_140_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_140_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_140 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_140 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_140_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eallchar as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_allchar) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_140
  · simp only [ite_true]
    exact case_140_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_141_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_141_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_141 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_141 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_141_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2enone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_141
  store_step with CtorSpec.eo_RegLan.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_141 using hn_a0

/-- Case 141 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_141_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_141_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_141 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_141 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_141_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2enone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_none) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_141
  · simp only [ite_true]
    exact case_141_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_142_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_142_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_142 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_142 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_142_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eall.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_142
  store_step with CtorSpec.eo_RegLan.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_142 using hn_a0

/-- Case 142 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_142_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_142_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_142 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_142 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_142_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eall as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_all) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_142
  · simp only [ite_true]
    exact case_142_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_143_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_143_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_143 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_143 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_143_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_143
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_143
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5fre s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_143 using hn_a0 hn_v1 hn_v2

/-- Case 143 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_143_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_143_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_143 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_143 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_143_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_143
  · simp only [ite_true]
    exact case_143_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_144_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_144_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_144 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_144 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_144_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_144
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_144
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2a s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_144 using hn_a0 hn_v1 hn_v2

/-- Case 144 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_144_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_144_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_144 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_144 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_144_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_144
  · simp only [ite_true]
    exact case_144_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_145_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_145_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_145 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_145 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_145_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_145
  store_step with CtorSpec.eo_re_2e_2b.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_145
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2a s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_145 using hn_a0 hn_v1 hn_v2

/-- Case 145 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_145_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_145_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_145 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_145 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_145_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_plus) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_145
  · simp only [ite_true]
    exact case_145_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_146_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_146_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_146 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_146 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_146_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_146
  pat_destruct CtorSpec.eo_re_2e_5e.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_typeof.case_146
  obtain hn_v4 := CtorSpec.eo_re_2e_5e.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5ftypeof s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_5e s2 v5 v4 v6 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v4 h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv2 s2 v4 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_typeof.case_146 using hn_a0 hn_v1 hn_v2 hn_v4

theorem case_147_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_147_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_147 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_147 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_147_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_147
  store_step with CtorSpec.eo_re_2eopt.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_147
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2a s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_147 using hn_a0 hn_v1 hn_v2

/-- Case 147 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_147_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_147_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_147 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_147 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_147_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2eopt as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_opt) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_147
  · simp only [ite_true]
    exact case_147_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_148_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_148_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_148 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_148 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_148_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_148
  store_step with CtorSpec.eo_re_2ecomp.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_148
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2a s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_148 using hn_a0 hn_v1 hn_v2

/-- Case 148 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_148_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_148_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_148 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_148 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_148_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2ecomp as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_comp) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_148
  · simp only [ite_true]
    exact case_148_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_149_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_149_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_149 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_149 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_149_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_149
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_149
  store_step with CtorSpec.eo_re_2erange.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_149
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2erange s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_149 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 149 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_149_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_149_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_149 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_149 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_149_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2erange as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_range) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_149
  · simp only [ite_true]
    exact case_149_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_150_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_150_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_150 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_150 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_150_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_150
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_150
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_150
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2b_2b s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_150 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 150 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_150_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_150_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_150 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_150 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_150_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_150
  · simp only [ite_true]
    exact case_150_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_151_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_151_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_151 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_151 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_151_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_151
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_151
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_151
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2b_2b s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_151 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 151 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_151_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_151_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_151 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_151 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_151_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_151
  · simp only [ite_true]
    exact case_151_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_152_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_152_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_152 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_152 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_152_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_152
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_152
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_152
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2b_2b s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_152 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 152 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_152_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_152_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_152 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_152 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_152_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_152
  · simp only [ite_true]
    exact case_152_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_153_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_153_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_153 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_153 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_153_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_153
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_153
  store_step with CtorSpec.eo_re_2ediff.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_153
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2e_2b_2b s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_153 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 153 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_153_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_153_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_153 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_153 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_153_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2ediff as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_diff) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_153
  · simp only [ite_true]
    exact case_153_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_154_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_154_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_154 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_154 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_154_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_154
  pat_destruct CtorSpec.eo_re_2eloop.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ ⟨v5, x_v5, h_v5⟩ else hinv hG in EoCases.__eo_typeof.case_154
  obtain ⟨hn_v4, hn_v5⟩ := CtorSpec.eo_re_2eloop.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5ftypeof s v4 _ hinv h64 hrem h_v4 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 dropping hinv1 s1
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v4 h_v5 h_v6 h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fre_2eloop s3 v6 v4 v7 v5 v8 _ _ _ _ _ hinv3 h64 (hG.rem hrem) h_v6 h_v4 h_v7 h_v5 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v4 h_v5 h_v6 h_v7 h_v8 hinv3 s3 v4 v5 v6 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_154 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_155_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_155_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_155 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_155 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_155_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_155
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_155
  store_step with CtorSpec.eo_str_2ein_5fre.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_155
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2ein_5fre s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_155 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 155 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_155_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_155_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_155 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_155 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_155_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_str_2ein_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_in_re) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_155
  · simp only [ite_true]
    exact case_155_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_156_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_156_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_156 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_156 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_156_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_156
  store_step with CtorSpec.eo_seq_2eunit.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_156
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fseq_2eunit s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_156 using hn_a0 hn_v1 hn_v2

/-- Case 156 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_156_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_156_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_156 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_156 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_156_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_seq_2eunit as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.seq_unit) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_156
  · simp only [ite_true]
    exact case_156_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_157_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_157_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_157 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_157 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_157_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_157
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_157
  store_step with CtorSpec.eo_seq_2enth.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_157
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fseq_2enth s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_157 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 157 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_157_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_157_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_157 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_157 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_157_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_seq_2enth as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.seq_nth) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_157
  · simp only [ite_true]
    exact case_157_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_158_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_158_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_158 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_158 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_158_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__eo_typeof.case_158
  obtain ⟨hn_v1, hn_v2, hn_v3⟩ := CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v3 h_v4 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof s2 v3 _ hinv2 h64 (hG.rem hrem) h_v3 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_v3 hinv2 s2 v3
  store_step with ih.eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent s3 v4 v5 v6 _ _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v5 h_v6 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv3 s3 v4 v5 v6
  case_done hinv4 hG with h_v7 in EoCases.__eo_typeof.case_158 using hn_a0 hn_v1 hn_v2 hn_v3

/-- Case 158 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_158_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_158_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_158 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_158 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_158_eo__24eo_5ftypeof s a0 = case_158_eo__24eo_5ftypeof s a0 from by
    unfold try_158_eo__24eo_5ftypeof case_158_eo__24eo_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_158_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_159_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_159_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_159 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_159 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_159_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_159
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_159
  store_step with CtorSpec.eo__40strings_5fdeq_5fdiff.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_159
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_159 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 159 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_159_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_159_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_159 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_159 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_159_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40strings_5fdeq_5fdiff as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_deq_diff) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_159
  · simp only [ite_true]
    exact case_159_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_160_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_160_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_160 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_160 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_160_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_160
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_160
  store_step with CtorSpec.eo__40strings_5fstoi_5fresult.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_160
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_160 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 160 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_160_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_160_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_160 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_160 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_160_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40strings_5fstoi_5fresult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_stoi_result) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_160
  · simp only [ite_true]
    exact case_160_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_161_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_161_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_161 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_161 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_161_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_161
  store_step with CtorSpec.eo__40strings_5fstoi_5fnon_5fdigit.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_161
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eto_5fcode s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_161 using hn_a0 hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 161 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_161_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_161_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_161 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_161 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_161_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40strings_5fstoi_5fnon_5fdigit as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_stoi_non_digit) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_161
  · simp only [ite_true]
    exact case_161_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_162_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_162_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_162 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_162 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_162_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_162
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_162
  store_step with CtorSpec.eo__40strings_5fitos_5fresult.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_162
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fdiv s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_162 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 162 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_162_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_162_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_162 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_162 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_162_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40strings_5fitos_5fresult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_itos_result) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_162
  · simp only [ite_true]
    exact case_162_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_163_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_163_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_163 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_163 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_163_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_163
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_163
  store_step with CtorSpec.eo__40strings_5fnum_5foccur.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_163
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_163 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 163 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_163_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_163_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_163 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_163 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_163_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40strings_5fnum_5foccur as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_num_occur) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_163
  · simp only [ite_true]
    exact case_163_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_164_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_164_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_164 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_164 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_164_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_164
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_164
  store_step with CtorSpec.eo__40strings_5fnum_5foccur_5fre.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_164
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_164 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 164 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_164_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_164_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_164 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_164 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_164_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40strings_5fnum_5foccur_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_num_occur_re) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_164
  · simp only [ite_true]
    exact case_164_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_165_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_165_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_165 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_165 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_165_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_165
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_165
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_165
  store_step with CtorSpec.eo__40strings_5foccur_5findex.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_165
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eindexof s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_165 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option linter.internalConstructors false in
/-- Case 165 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_165_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_165_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_165 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_165 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_165_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo__40strings_5foccur_5findex as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_occur_index) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_165
  · simp only [ite_true]
    exact case_165_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_166_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_166_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_166 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_166 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_166_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_166
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_166
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_166
  store_step with CtorSpec.eo__40strings_5foccur_5findex_5fre.constant s hinv h64 as ⟨v9, s1, hinv1, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping h_a0 h_v1 h_v4 v1 v4
  pat_same v7 v9 with h_v7 h_v9 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_166
  store_step with ih.eo__24eo_5ftypeof s1 v8 _ hinv1 h64 (hG.rem hrem) h_v8 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 h_v9 hinv1 s1 v7 v8 v9
  store_step with ih.eo__24eo_5ftypeof s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v10 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24eo_5ftypeof s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 h_v11 dropping h_v2 hinv3 s3 v2
  store_step with ih.eo__24eo_5ftypeof_5fstr_2eindexof_5fre s4 v10 v11 v12 _ _ _ hinv4 h64 (hG.rem hrem) h_v10 h_v11 h_v12 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v11 h_v12 hinv4 s4 v10 v11 v12
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof.case_166 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8

set_option linter.internalConstructors false in
/-- Case 166 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_166_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_166_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_166 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_166 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_166_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 3#u32 schema.Constructor.eo__40strings_5foccur_5findex_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_occur_index_re) y1) y2) y3) := by
      intro y1 y2 y3 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_166
  · simp only [ite_true]
    exact case_166_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_167_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_167_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_167 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_167 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_167_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_167
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_167
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_167
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_167
  store_step with CtorSpec.eo__40strings_5freplace_5fall_5fresult.constant s hinv h64 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_a0 h_v1 h_v4 h_v7 v1 v4 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_167
  store_step with ih.eo__24eo_5ftypeof s1 v11 _ hinv1 h64 (hG.rem hrem) h_v11 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 h_v12 hinv1 s1 v10 v11 v12
  store_step with ih.eo__24eo_5ftypeof s2 v8 _ hinv2 h64 (hG.rem hrem) h_v8 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping h_v8 hinv2 s2 v8
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v13 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v13 h_v14 h_v15 dropping h_v2 hinv4 s4 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult s5 v13 v14 v15 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v13 h_v14 h_v15 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v13 h_v14 h_v15 h_v16 hinv5 s5 v13 v14 v15 v16
  case_done hinv6 hG with h_v17 in EoCases.__eo_typeof.case_167 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

set_option linter.internalConstructors false in
/-- Case 167 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_167_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_167_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_167 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_167 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_167_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 4#u32 schema.Constructor.eo__40strings_5freplace_5fall_5fresult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3 y4, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_replace_all_result) y1) y2) y3) y4) := by
      intro y1 y2 y3 y4 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_167
  · simp only [ite_true]
    exact case_167_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_168_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_168_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_168 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_168 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_168_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_168
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_168
  pat_unapply h_v4 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_168
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_168
  store_step with CtorSpec.eo__40strings_5freplace_5fre_5fall_5fresult.constant s hinv h64 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_v2 h_v5 h_v8 h_v10 h_v11 dropping h_a0 h_v1 h_v4 h_v7 v1 v4 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_168
  store_step with ih.eo__24eo_5ftypeof s1 v11 _ hinv1 h64 (hG.rem hrem) h_v11 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v8 dropping h_v10 h_v11 h_v12 hinv1 s1 v10 v11 v12
  store_step with ih.eo__24eo_5ftypeof s2 v8 _ hinv2 h64 (hG.rem hrem) h_v8 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v13 dropping h_v8 hinv2 s2 v8
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v13 h_v14 dropping h_v5 hinv3 s3 v5
  store_step with ih.eo__24eo_5ftypeof s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v13 h_v14 h_v15 dropping h_v2 hinv4 s4 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult s5 v13 v14 v15 v16 _ _ _ _ hinv5 h64 (hG.rem hrem) h_v13 h_v14 h_v15 h_v16 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_v13 h_v14 h_v15 h_v16 hinv5 s5 v13 v14 v15 v16
  case_done hinv6 hG with h_v17 in EoCases.__eo_typeof.case_168 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

set_option linter.internalConstructors false in
/-- Case 168 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_168_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_168_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_168 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_168 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_168_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 4#u32 schema.Constructor.eo__40strings_5freplace_5fre_5fall_5fresult as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2 y3 y4, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_strings_replace_re_all_result) y1) y2) y3) y4) := by
      intro y1 y2 y3 y4 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_168
  · simp only [ite_true]
    exact case_168_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_169_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_169_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_169 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_169 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_169_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40witness_5fstring_5flength.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__eo_typeof.case_169
  obtain ⟨hn_v1, hn_v2, hn_v3⟩ := CtorSpec.eo__40witness_5fstring_5flength.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_v1 h_v2 h_v3 dropping h_a0
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v1 h_v3 h_v4 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof s2 v3 _ hinv2 h64 (hG.rem hrem) h_v3 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying h_v1 h_v4 h_v5 dropping h_v3 hinv2 s2 v3
  store_step with ih.eo__24eo_5ftypeof_5f_40witness_5fstring_5flength s3 v4 v1 v5 v6 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v1 h_v5 h_v6 as ⟨v7, s4, hinv4, h_v7⟩ growing hG carrying dropping h_v1 h_v4 h_v5 h_v6 hinv3 s3 v1 v4 v5 v6
  case_done hinv4 hG with h_v7 in EoCases.__eo_typeof.case_169 using hn_a0 hn_v1 hn_v2 hn_v3

/-- Case 169 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_169_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_169_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_169 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_169 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_169_eo__24eo_5ftypeof s a0 = case_169_eo__24eo_5ftypeof s a0 from by
    unfold try_169_eo__24eo_5ftypeof case_169_eo__24eo_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_169_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_170_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_170_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_170 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_170 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_170_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_170
  pat_destruct CtorSpec.eo_is.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_typeof.case_170
  obtain hn_v4 := CtorSpec.eo_is.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5ftypeof s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v5 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof_5fis s2 v5 v6 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv2 s2 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_typeof.case_170 using hn_a0 hn_v1 hn_v2 hn_v4

theorem case_171_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_171_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_171 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_171 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_171_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_171
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_171
  pat_destruct CtorSpec.eo_update.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__eo_typeof.case_171
  obtain hn_v7 := CtorSpec.eo_update.fields_ne_stuck hinv h_v4
  store_step with ih.eo__24eo_5ftypeof s v7 _ hinv h64 hrem h_v7 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v1 h_v4 h_v7 v1 v4 v7
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v2 h_v8 dropping h_v5 hinv1 s1 v5
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_v8 h_v9 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fupdate s3 v8 v9 v10 _ _ _ hinv3 h64 (hG.rem hrem) h_v8 h_v9 h_v10 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying dropping h_v10 h_v8 h_v9 hinv3 s3 v10 v8 v9
  case_done hinv4 hG with h_v11 in EoCases.__eo_typeof.case_171 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

theorem case_172_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_172_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_172 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_172 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_172_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_UnitTuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_172
  store_step with CtorSpec.eo__24emb_5fType.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_172 using hn_a0

/-- Case 172 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_172_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_172_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_172 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_172 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_172_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_UnitTuple as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.UnitTuple) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_172
  · simp only [ite_true]
    exact case_172_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_173_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_173_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_173 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_173 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_173_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_173
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_173
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_173
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40_40Pair s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_173 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 173 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_173_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_173_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_173 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_173 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_173_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_Tuple as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Tuple) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_173
  · simp only [ite_true]
    exact case_173_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_174_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_174_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_174 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_174 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_174_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_tuple_2eunit.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_174
  store_step with CtorSpec.eo_UnitTuple.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_174 using hn_a0

/-- Case 174 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_174_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_174_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_174 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_174 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_174_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_tuple_2eunit as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.tuple_unit) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_174
  · simp only [ite_true]
    exact case_174_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_175_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_175_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_175 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_175 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_175_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_175
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_175
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_175
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5ftuple s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_175 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 175 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_175_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_175_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_175 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_175 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_175_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_tuple as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.tuple) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_175
  · simp only [ite_true]
    exact case_175_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_176_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_176_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_176 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_176 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_176_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_176
  pat_destruct CtorSpec.eo_tuple_2eselect.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_typeof.case_176
  obtain hn_v4 := CtorSpec.eo_tuple_2eselect.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5ftypeof s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof_5ftuple_2eselect s2 v5 v4 v6 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v4 h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv2 s2 v4 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_typeof.case_176 using hn_a0 hn_v1 hn_v2 hn_v4

theorem case_177_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_177_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_177 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_177 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_177_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_177
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_177
  pat_destruct CtorSpec.eo_tuple_2eupdate.destruct h_v4 as ⟨v7, x_v7, h_v7⟩ else hinv hG in EoCases.__eo_typeof.case_177
  obtain hn_v7 := CtorSpec.eo_tuple_2eupdate.fields_ne_stuck hinv h_v4
  store_step with ih.eo__24eo_5ftypeof s v7 _ hinv h64 hrem h_v7 as ⟨v8, s1, hinv1, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_a0 h_v1 h_v4 v1 v4
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying h_v2 h_v7 h_v8 dropping h_v5 hinv1 s1 v5
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v10, s3, hinv3, h_v10⟩ growing hG carrying h_v7 h_v8 h_v9 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5ftuple_2eupdate s3 v8 v7 v9 v10 _ _ _ _ hinv3 h64 (hG.rem hrem) h_v8 h_v7 h_v9 h_v10 as ⟨v11, s4, hinv4, h_v11⟩ growing hG carrying dropping h_v10 h_v7 h_v8 h_v9 hinv3 s3 v10 v7 v8 v9
  case_done hinv4 hG with h_v11 in EoCases.__eo_typeof.case_177 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7

theorem case_178_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_178_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_178 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_178 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_178_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_178
  store_step with CtorSpec.eo_Set.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_178
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fSeq s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_178 using hn_a0 hn_v1 hn_v2

/-- Case 178 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_178_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_178_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_178 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_178 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_178_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_Set as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Set) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_178
  · simp only [ite_true]
    exact case_178_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_179_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_179_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_179 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_179 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_179_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo_set_2eempty.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ else hinv hG in EoCases.__eo_typeof.case_179
  obtain hn_v1 := CtorSpec.eo_set_2eempty.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v2, s1, hinv1, h_v2⟩ growing hG carrying h_v1 dropping h_a0
  store_step with ih.eo__24eo_5ftypeof_5fset_2eempty s1 v2 v1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_v1 as ⟨v3, s2, hinv2, h_v3⟩ growing hG carrying dropping h_v1 h_v2 hinv1 s1 v1 v2
  case_done hinv2 hG with h_v3 in EoCases.__eo_typeof.case_179 using hn_a0 hn_v1

/-- Case 179 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_179_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_179_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_179 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_179 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_179_eo__24eo_5ftypeof s a0 = case_179_eo__24eo_5ftypeof s a0 from by
    unfold try_179_eo__24eo_5ftypeof case_179_eo__24eo_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_179_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_180_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_180_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_180 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_180 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_180_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_180
  store_step with CtorSpec.eo_set_2esingleton.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_180
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fset_2esingleton s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_180 using hn_a0 hn_v1 hn_v2

/-- Case 180 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_180_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_180_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_180 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_180 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_180_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_set_2esingleton as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_singleton) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_180
  · simp only [ite_true]
    exact case_180_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_181_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_181_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_181 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_181 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_181_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_181
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_181
  store_step with CtorSpec.eo_set_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_181
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2eunion s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_181 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 181 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_181_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_181_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_181 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_181 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_181_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_181
  · simp only [ite_true]
    exact case_181_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_182_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_182_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_182 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_182 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_182_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_182
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_182
  store_step with CtorSpec.eo_set_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_182
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2eunion s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_182 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 182 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_182_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_182_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_182 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_182 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_182_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_182
  · simp only [ite_true]
    exact case_182_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_183_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_183_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_183 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_183 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_183_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_183
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_183
  store_step with CtorSpec.eo_set_2eminus.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_183
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2eunion s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_183 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 183 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_183_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_183_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_183 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_183 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_183_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2eminus as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_minus) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_183
  · simp only [ite_true]
    exact case_183_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_184_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_184_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_184 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_184 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_184_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_184
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_184
  store_step with CtorSpec.eo_set_2emember.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_184
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2emember s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_184 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 184 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_184_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_184_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_184 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_184 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_184_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2emember as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_member) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_184
  · simp only [ite_true]
    exact case_184_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_185_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_185_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_185 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_185 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_185_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_185
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_185
  store_step with CtorSpec.eo_set_2esubset.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_185
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2esubset s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_185 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 185 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_185_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_185_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_185 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_185 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_185_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2esubset as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_subset) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_185
  · simp only [ite_true]
    exact case_185_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_186_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_186_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_186 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_186 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_186_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_186
  store_step with CtorSpec.eo_set_2echoose.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_186
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fset_2echoose s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_186 using hn_a0 hn_v1 hn_v2

/-- Case 186 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_186_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_186_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_186 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_186 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_186_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_set_2echoose as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_choose) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_186
  · simp only [ite_true]
    exact case_186_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_187_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_187_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_187 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_187 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_187_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_187
  store_step with CtorSpec.eo_set_2eis_5fempty.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_187
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fset_2eis_5fempty s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_187 using hn_a0 hn_v1 hn_v2

/-- Case 187 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_187_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_187_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_187 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_187 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_187_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_set_2eis_5fempty as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_is_empty) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_187
  · simp only [ite_true]
    exact case_187_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_188_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_188_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_188 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_188 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_188_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_188
  store_step with CtorSpec.eo_set_2eis_5fsingleton.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_188
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5fset_2eis_5fempty s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_188 using hn_a0 hn_v1 hn_v2

/-- Case 188 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_188_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_188_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_188 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_188 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_188_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_set_2eis_5fsingleton as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_is_singleton) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_188
  · simp only [ite_true]
    exact case_188_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_189_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_189_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_189 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_189 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_189_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_189
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_189
  store_step with CtorSpec.eo_set_2einsert.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_189
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fset_2einsert s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_189 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 189 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_189_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_189_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_189 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_189 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_189_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_set_2einsert as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.set_insert) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_189
  · simp only [ite_true]
    exact case_189_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_190_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_190_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_190 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_190 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_190_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_190
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_190
  store_step with CtorSpec.eo__40sets_5fdeq_5fdiff.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_190
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_190 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 190 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_190_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_190_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_190 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_190 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_190_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40sets_5fdeq_5fdiff as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_sets_deq_diff) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_190
  · simp only [ite_true]
    exact case_190_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_191_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_191_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_191 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_191 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_191_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_191
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_191
  store_step with CtorSpec.eo__2f.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_191
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_2f s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_191 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 191 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_191_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_191_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_191 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_191 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_191_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_191
  · simp only [ite_true]
    exact case_191_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_192_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_192_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_192 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_192 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_192_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_192
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_192
  store_step with CtorSpec.eo__2f_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_192
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_2f s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_192 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 192 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_192_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_192_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_192 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_192 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_192_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_192
  · simp only [ite_true]
    exact case_192_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_193_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_193_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_193 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_193 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_193_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_193
  store_step with CtorSpec.eo__40div_5fby_5fzero.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_193
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5f_40div_5fby_5fzero s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_193 using hn_a0 hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 193 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_193_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_193_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_193 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_193 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_193_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40div_5fby_5fzero as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at_div_by_zero) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_193
  · simp only [ite_true]
    exact case_193_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_194_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_194_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_194 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_194 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_194_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40Monomial.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_194
  store_step with CtorSpec.eo__24emb_5fType.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_194 using hn_a0

set_option linter.internalConstructors false in
/-- Case 194 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_194_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_194_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_194 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_194 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_194_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40Monomial as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_Monomial) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_194
  · simp only [ite_true]
    exact case_194_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_195_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_195_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_195 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_195 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_195_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_195
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_195
  store_step with CtorSpec.eo__40_40mon.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_195
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40_40mon s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_195 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 195 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_195_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_195_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_195 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_195 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_195_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40mon as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_mon) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_195
  · simp only [ite_true]
    exact case_195_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_196_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_196_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_196 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_196 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_196_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40Polynomial.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_196
  store_step with CtorSpec.eo__24emb_5fType.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_196 using hn_a0

set_option linter.internalConstructors false in
/-- Case 196 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_196_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_196_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_196 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_196 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_196_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40Polynomial as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_Polynomial) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_196
  · simp only [ite_true]
    exact case_196_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_197_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_197_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_197 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_197 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_197_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_197
  store_step with CtorSpec.eo__40_40Polynomial.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof.case_197 using hn_a0

set_option linter.internalConstructors false in
/-- Case 197 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_197_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_197_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_197 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_197 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_197_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_197
  · simp only [ite_true]
    exact case_197_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_198_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_198_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_198 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_198 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_198_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_198
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_198
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_198
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40_40poly s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_198 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 198 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_198_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_198_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_198 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_198 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_198_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_198
  · simp only [ite_true]
    exact case_198_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_199_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_199_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_199 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_199 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_199_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_199
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_199
  store_step with CtorSpec.eo_forall.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_199
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fforall s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_199 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 199 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_199_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_199_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_199 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_199 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_199_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_forall as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.forall) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_199
  · simp only [ite_true]
    exact case_199_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_200_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_200_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_200 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_200 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_200_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_200
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_200
  store_step with CtorSpec.eo_exists.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_200
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5fforall s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_200 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 200 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_200_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_200_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_200 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_200 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_200_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_exists as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.exists) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_200
  · simp only [ite_true]
    exact case_200_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_201_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_201_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_201 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_201 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_201_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40quantifiers_5fskolemize.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_typeof.case_201
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__40quantifiers_5fskolemize.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v1 h_v2 h_v3 dropping hinv1 s1
  store_step with ih.eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize s2 v3 v1 v4 v2 _ _ _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v1 h_v4 h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v1 h_v2 h_v3 h_v4 hinv2 s2 v1 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_201 using hn_a0 hn_v1 hn_v2

/-- Case 201 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_201_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_201_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_201 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_201 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_201_eo__24eo_5ftypeof s a0 = case_201_eo__24eo_5ftypeof s a0 from by
    unfold try_201_eo__24eo_5ftypeof case_201_eo__24eo_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_201_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_202_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_202_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_202 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_202 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_202_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_202
  pat_destruct CtorSpec.eo_int_5fto_5fbv.destruct h_v1 as ⟨v4, x_v4, h_v4⟩ else hinv hG in EoCases.__eo_typeof.case_202
  obtain hn_v4 := CtorSpec.eo_int_5fto_5fbv.fields_ne_stuck hinv h_v1
  store_step with ih.eo__24eo_5ftypeof s v4 _ hinv h64 hrem h_v4 as ⟨v5, s1, hinv1, h_v5⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v6, s2, hinv2, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof_5fint_5fto_5fbv s2 v5 v4 v6 _ _ _ hinv2 h64 (hG.rem hrem) h_v5 h_v4 h_v6 as ⟨v7, s3, hinv3, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv2 s2 v4 v5 v6
  case_done hinv3 hG with h_v7 in EoCases.__eo_typeof.case_202 using hn_a0 hn_v1 hn_v2 hn_v4

theorem case_203_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_203_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_203 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_203 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_203_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_203
  store_step with CtorSpec.eo_ubv_5fto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_203
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5f_40bvsize s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_203 using hn_a0 hn_v1 hn_v2

/-- Case 203 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_203_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_203_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_203 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_203 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_203_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_ubv_5fto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.ubv_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_203
  · simp only [ite_true]
    exact case_203_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_204_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_204_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_204 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_204 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_204_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_204
  store_step with CtorSpec.eo_sbv_5fto_5fint.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_204
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24eo_5ftypeof_5f_40bvsize s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_204 using hn_a0 hn_v1 hn_v2

/-- Case 204 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_204_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_204_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_204 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_204 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_204_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_sbv_5fto_5fint as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.sbv_to_int) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_204
  · simp only [ite_true]
    exact case_204_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_205_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_205_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_205 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_205 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_205_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_205
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_205
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eo_typeof.case_205
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24eo_5ftypeof s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eo_5ftypeof_5f_40_40aci_5fsorted s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof.case_205 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 205 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_205_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_205_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_205 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_205 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_205_eo__24eo_5ftypeof
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40aci_5fsorted as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_aci_sorted) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_typeof.case_205
  · simp only [ite_true]
    exact case_205_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_206_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_206_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_206 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_206 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_206_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40const.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__eo_typeof.case_206
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__40const.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping hinv1 s1
  store_step with ih.eo__24eo_5ftypeof_5f_40const s2 v3 v4 v2 _ _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 h_v2 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v3 h_v4 hinv2 s2 v2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_206 using hn_a0 hn_v1 hn_v2

/-- Case 206 of `$eo_typeof`, called behind the test of its first pattern. -/
theorem try_206_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_206_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_206 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_206 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_206_eo__24eo_5ftypeof s a0 = case_206_eo__24eo_5ftypeof s a0 from by
    unfold try_206_eo__24eo_5ftypeof case_206_eo__24eo_5ftypeof
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_206_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_207_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_207_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof.case_207 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_207 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_207_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof.case_207
  store_step with ih.eo__24eo_5ftypeof s v1 _ hinv h64 hrem h_v1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24eo_5ftypeof s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_v2 hinv1 s1 v2
  store_step with ih.eo__24eo_5ftypeof_5fapply s2 v3 v4 _ _ hinv2 h64 (hG.rem hrem) h_v3 h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 hinv2 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof.case_207 using hn_a0 hn_v1 hn_v2

theorem cases_0_0_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_0 x_a0 = none ∧ EoCases.__eo_typeof.case_1 x_a0 = none ∧ EoCases.__eo_typeof.case_2 x_a0 = none ∧ EoCases.__eo_typeof.case_3 x_a0 = none ∧ EoCases.__eo_typeof.case_4 x_a0 = none ∧ EoCases.__eo_typeof.case_5 x_a0 = none ∧ EoCases.__eo_typeof.case_6 x_a0 = none ∧ EoCases.__eo_typeof.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_0_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [] ++ [EoCases.__eo_typeof.case_0 x_a0] ++ [EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with try_1_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0] ++ [EoCases.__eo_typeof.case_1 x_a0] ++ [EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with try_2_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0] ++ [EoCases.__eo_typeof.case_2 x_a0] ++ [EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with try_3_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0] ++ [EoCases.__eo_typeof.case_3 x_a0] ++ [EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_step with try_4_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0] ++ [EoCases.__eo_typeof.case_4 x_a0] ++ [EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with try_5_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0] ++ [EoCases.__eo_typeof.case_5 x_a0] ++ [EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with try_6_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0] ++ [EoCases.__eo_typeof.case_6 x_a0] ++ [EoCases.__eo_typeof.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with try_7_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0, EoCases.__eo_typeof.case_7 x_a0] = [EoCases.__eo_typeof.case_0 x_a0, EoCases.__eo_typeof.case_1 x_a0, EoCases.__eo_typeof.case_2 x_a0, EoCases.__eo_typeof.case_3 x_a0, EoCases.__eo_typeof.case_4 x_a0, EoCases.__eo_typeof.case_5 x_a0, EoCases.__eo_typeof.case_6 x_a0] ++ [EoCases.__eo_typeof.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_8 x_a0 = none ∧ EoCases.__eo_typeof.case_9 x_a0 = none ∧ EoCases.__eo_typeof.case_10 x_a0 = none ∧ EoCases.__eo_typeof.case_11 x_a0 = none ∧ EoCases.__eo_typeof.case_12 x_a0 = none ∧ EoCases.__eo_typeof.case_13 x_a0 = none ∧ EoCases.__eo_typeof.case_14 x_a0 = none ∧ EoCases.__eo_typeof.case_15 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_8_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [] ++ [EoCases.__eo_typeof.case_8 x_a0] ++ [EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with try_9_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0] ++ [EoCases.__eo_typeof.case_9 x_a0] ++ [EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with try_10_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0] ++ [EoCases.__eo_typeof.case_10 x_a0] ++ [EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_step with try_11_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0] ++ [EoCases.__eo_typeof.case_11 x_a0] ++ [EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hl_8 hl_9 hl_10
  group_step with case_12_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0] ++ [EoCases.__eo_typeof.case_12 x_a0] ++ [EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_12⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11
  group_step with try_13_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0] ++ [EoCases.__eo_typeof.case_13 x_a0] ++ [EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_13⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12
  group_step with try_14_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0] ++ [EoCases.__eo_typeof.case_14 x_a0] ++ [EoCases.__eo_typeof.case_15 x_a0] from rfl)
    otherwise ⟨hl_14⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13
  group_step with try_15_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0, EoCases.__eo_typeof.case_15 x_a0] = [EoCases.__eo_typeof.case_8 x_a0, EoCases.__eo_typeof.case_9 x_a0, EoCases.__eo_typeof.case_10 x_a0, EoCases.__eo_typeof.case_11 x_a0, EoCases.__eo_typeof.case_12 x_a0, EoCases.__eo_typeof.case_13 x_a0, EoCases.__eo_typeof.case_14 x_a0] ++ [EoCases.__eo_typeof.case_15 x_a0] ++ [] from rfl)
    otherwise ⟨hl_15⟩ using hn_a0 hl_8 hl_9 hl_10 hl_11 hl_12 hl_13 hl_14
  group_none hinv8 hG with ⟨hl_8, hl_9, hl_10, hl_11, hl_12, hl_13, hl_14, hl_15⟩

theorem cases_0_2_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_16 x_a0 = none ∧ EoCases.__eo_typeof.case_17 x_a0 = none ∧ EoCases.__eo_typeof.case_18 x_a0 = none ∧ EoCases.__eo_typeof.case_19 x_a0 = none ∧ EoCases.__eo_typeof.case_20 x_a0 = none ∧ EoCases.__eo_typeof.case_21 x_a0 = none ∧ EoCases.__eo_typeof.case_22 x_a0 = none ∧ EoCases.__eo_typeof.case_23 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_16_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [] ++ [EoCases.__eo_typeof.case_16 x_a0] ++ [EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_16⟩ using hn_a0
  group_step with try_17_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0] ++ [EoCases.__eo_typeof.case_17 x_a0] ++ [EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_17⟩ using hn_a0 hl_16
  group_step with try_18_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0] ++ [EoCases.__eo_typeof.case_18 x_a0] ++ [EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_18⟩ using hn_a0 hl_16 hl_17
  group_step with try_19_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0] ++ [EoCases.__eo_typeof.case_19 x_a0] ++ [EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_19⟩ using hn_a0 hl_16 hl_17 hl_18
  group_step with try_20_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0] ++ [EoCases.__eo_typeof.case_20 x_a0] ++ [EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_20⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19
  group_step with try_21_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0] ++ [EoCases.__eo_typeof.case_21 x_a0] ++ [EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_21⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20
  group_step with try_22_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0] ++ [EoCases.__eo_typeof.case_22 x_a0] ++ [EoCases.__eo_typeof.case_23 x_a0] from rfl)
    otherwise ⟨hl_22⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21
  group_step with try_23_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0, EoCases.__eo_typeof.case_23 x_a0] = [EoCases.__eo_typeof.case_16 x_a0, EoCases.__eo_typeof.case_17 x_a0, EoCases.__eo_typeof.case_18 x_a0, EoCases.__eo_typeof.case_19 x_a0, EoCases.__eo_typeof.case_20 x_a0, EoCases.__eo_typeof.case_21 x_a0, EoCases.__eo_typeof.case_22 x_a0] ++ [EoCases.__eo_typeof.case_23 x_a0] ++ [] from rfl)
    otherwise ⟨hl_23⟩ using hn_a0 hl_16 hl_17 hl_18 hl_19 hl_20 hl_21 hl_22
  group_none hinv8 hG with ⟨hl_16, hl_17, hl_18, hl_19, hl_20, hl_21, hl_22, hl_23⟩

theorem cases_0_3_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_3_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_24 x_a0 = none ∧ EoCases.__eo_typeof.case_25 x_a0 = none ∧ EoCases.__eo_typeof.case_26 x_a0 = none ∧ EoCases.__eo_typeof.case_27 x_a0 = none ∧ EoCases.__eo_typeof.case_28 x_a0 = none ∧ EoCases.__eo_typeof.case_29 x_a0 = none ∧ EoCases.__eo_typeof.case_30 x_a0 = none ∧ EoCases.__eo_typeof.case_31 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_3_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_24_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [] ++ [EoCases.__eo_typeof.case_24 x_a0] ++ [EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_24⟩ using hn_a0
  group_step with try_25_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0] ++ [EoCases.__eo_typeof.case_25 x_a0] ++ [EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_25⟩ using hn_a0 hl_24
  group_step with try_26_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0] ++ [EoCases.__eo_typeof.case_26 x_a0] ++ [EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_26⟩ using hn_a0 hl_24 hl_25
  group_step with try_27_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0] ++ [EoCases.__eo_typeof.case_27 x_a0] ++ [EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_27⟩ using hn_a0 hl_24 hl_25 hl_26
  group_step with try_28_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0] ++ [EoCases.__eo_typeof.case_28 x_a0] ++ [EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_28⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27
  group_step with try_29_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0] ++ [EoCases.__eo_typeof.case_29 x_a0] ++ [EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_29⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28
  group_step with try_30_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0] ++ [EoCases.__eo_typeof.case_30 x_a0] ++ [EoCases.__eo_typeof.case_31 x_a0] from rfl)
    otherwise ⟨hl_30⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29
  group_step with try_31_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0, EoCases.__eo_typeof.case_31 x_a0] = [EoCases.__eo_typeof.case_24 x_a0, EoCases.__eo_typeof.case_25 x_a0, EoCases.__eo_typeof.case_26 x_a0, EoCases.__eo_typeof.case_27 x_a0, EoCases.__eo_typeof.case_28 x_a0, EoCases.__eo_typeof.case_29 x_a0, EoCases.__eo_typeof.case_30 x_a0] ++ [EoCases.__eo_typeof.case_31 x_a0] ++ [] from rfl)
    otherwise ⟨hl_31⟩ using hn_a0 hl_24 hl_25 hl_26 hl_27 hl_28 hl_29 hl_30
  group_none hinv8 hG with ⟨hl_24, hl_25, hl_26, hl_27, hl_28, hl_29, hl_30, hl_31⟩

theorem cases_0_4_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_4_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_32 x_a0 = none ∧ EoCases.__eo_typeof.case_33 x_a0 = none ∧ EoCases.__eo_typeof.case_34 x_a0 = none ∧ EoCases.__eo_typeof.case_35 x_a0 = none ∧ EoCases.__eo_typeof.case_36 x_a0 = none ∧ EoCases.__eo_typeof.case_37 x_a0 = none ∧ EoCases.__eo_typeof.case_38 x_a0 = none ∧ EoCases.__eo_typeof.case_39 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_4_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_32_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [] ++ [EoCases.__eo_typeof.case_32 x_a0] ++ [EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_32⟩ using hn_a0
  group_step with try_33_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0] ++ [EoCases.__eo_typeof.case_33 x_a0] ++ [EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_33⟩ using hn_a0 hl_32
  group_step with try_34_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0] ++ [EoCases.__eo_typeof.case_34 x_a0] ++ [EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_34⟩ using hn_a0 hl_32 hl_33
  group_step with try_35_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0] ++ [EoCases.__eo_typeof.case_35 x_a0] ++ [EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_35⟩ using hn_a0 hl_32 hl_33 hl_34
  group_step with try_36_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0] ++ [EoCases.__eo_typeof.case_36 x_a0] ++ [EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_36⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35
  group_step with try_37_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0] ++ [EoCases.__eo_typeof.case_37 x_a0] ++ [EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_37⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36
  group_step with try_38_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0] ++ [EoCases.__eo_typeof.case_38 x_a0] ++ [EoCases.__eo_typeof.case_39 x_a0] from rfl)
    otherwise ⟨hl_38⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37
  group_step with try_39_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0, EoCases.__eo_typeof.case_39 x_a0] = [EoCases.__eo_typeof.case_32 x_a0, EoCases.__eo_typeof.case_33 x_a0, EoCases.__eo_typeof.case_34 x_a0, EoCases.__eo_typeof.case_35 x_a0, EoCases.__eo_typeof.case_36 x_a0, EoCases.__eo_typeof.case_37 x_a0, EoCases.__eo_typeof.case_38 x_a0] ++ [EoCases.__eo_typeof.case_39 x_a0] ++ [] from rfl)
    otherwise ⟨hl_39⟩ using hn_a0 hl_32 hl_33 hl_34 hl_35 hl_36 hl_37 hl_38
  group_none hinv8 hG with ⟨hl_32, hl_33, hl_34, hl_35, hl_36, hl_37, hl_38, hl_39⟩

theorem cases_0_5_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_5_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_40 x_a0 = none ∧ EoCases.__eo_typeof.case_41 x_a0 = none ∧ EoCases.__eo_typeof.case_42 x_a0 = none ∧ EoCases.__eo_typeof.case_43 x_a0 = none ∧ EoCases.__eo_typeof.case_44 x_a0 = none ∧ EoCases.__eo_typeof.case_45 x_a0 = none ∧ EoCases.__eo_typeof.case_46 x_a0 = none ∧ EoCases.__eo_typeof.case_47 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_5_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_40_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [] ++ [EoCases.__eo_typeof.case_40 x_a0] ++ [EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_40⟩ using hn_a0
  group_step with try_41_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0] ++ [EoCases.__eo_typeof.case_41 x_a0] ++ [EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_41⟩ using hn_a0 hl_40
  group_step with try_42_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0] ++ [EoCases.__eo_typeof.case_42 x_a0] ++ [EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_42⟩ using hn_a0 hl_40 hl_41
  group_step with try_43_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0] ++ [EoCases.__eo_typeof.case_43 x_a0] ++ [EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_43⟩ using hn_a0 hl_40 hl_41 hl_42
  group_step with try_44_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0] ++ [EoCases.__eo_typeof.case_44 x_a0] ++ [EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_44⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43
  group_step with try_45_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0] ++ [EoCases.__eo_typeof.case_45 x_a0] ++ [EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_45⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44
  group_step with try_46_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0] ++ [EoCases.__eo_typeof.case_46 x_a0] ++ [EoCases.__eo_typeof.case_47 x_a0] from rfl)
    otherwise ⟨hl_46⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45
  group_step with try_47_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0, EoCases.__eo_typeof.case_47 x_a0] = [EoCases.__eo_typeof.case_40 x_a0, EoCases.__eo_typeof.case_41 x_a0, EoCases.__eo_typeof.case_42 x_a0, EoCases.__eo_typeof.case_43 x_a0, EoCases.__eo_typeof.case_44 x_a0, EoCases.__eo_typeof.case_45 x_a0, EoCases.__eo_typeof.case_46 x_a0] ++ [EoCases.__eo_typeof.case_47 x_a0] ++ [] from rfl)
    otherwise ⟨hl_47⟩ using hn_a0 hl_40 hl_41 hl_42 hl_43 hl_44 hl_45 hl_46
  group_none hinv8 hG with ⟨hl_40, hl_41, hl_42, hl_43, hl_44, hl_45, hl_46, hl_47⟩

theorem cases_0_6_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_6_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_48 x_a0 = none ∧ EoCases.__eo_typeof.case_49 x_a0 = none ∧ EoCases.__eo_typeof.case_50 x_a0 = none ∧ EoCases.__eo_typeof.case_51 x_a0 = none ∧ EoCases.__eo_typeof.case_52 x_a0 = none ∧ EoCases.__eo_typeof.case_53 x_a0 = none ∧ EoCases.__eo_typeof.case_54 x_a0 = none ∧ EoCases.__eo_typeof.case_55 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_6_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_48_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [] ++ [EoCases.__eo_typeof.case_48 x_a0] ++ [EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_48⟩ using hn_a0
  group_step with try_49_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0] ++ [EoCases.__eo_typeof.case_49 x_a0] ++ [EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_49⟩ using hn_a0 hl_48
  group_step with try_50_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0] ++ [EoCases.__eo_typeof.case_50 x_a0] ++ [EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_50⟩ using hn_a0 hl_48 hl_49
  group_step with try_51_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0] ++ [EoCases.__eo_typeof.case_51 x_a0] ++ [EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_51⟩ using hn_a0 hl_48 hl_49 hl_50
  group_step with try_52_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0] ++ [EoCases.__eo_typeof.case_52 x_a0] ++ [EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_52⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51
  group_step with try_53_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0] ++ [EoCases.__eo_typeof.case_53 x_a0] ++ [EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_53⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52
  group_step with try_54_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0] ++ [EoCases.__eo_typeof.case_54 x_a0] ++ [EoCases.__eo_typeof.case_55 x_a0] from rfl)
    otherwise ⟨hl_54⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53
  group_step with try_55_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0, EoCases.__eo_typeof.case_55 x_a0] = [EoCases.__eo_typeof.case_48 x_a0, EoCases.__eo_typeof.case_49 x_a0, EoCases.__eo_typeof.case_50 x_a0, EoCases.__eo_typeof.case_51 x_a0, EoCases.__eo_typeof.case_52 x_a0, EoCases.__eo_typeof.case_53 x_a0, EoCases.__eo_typeof.case_54 x_a0] ++ [EoCases.__eo_typeof.case_55 x_a0] ++ [] from rfl)
    otherwise ⟨hl_55⟩ using hn_a0 hl_48 hl_49 hl_50 hl_51 hl_52 hl_53 hl_54
  group_none hinv8 hG with ⟨hl_48, hl_49, hl_50, hl_51, hl_52, hl_53, hl_54, hl_55⟩

theorem cases_0_7_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_7_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_56 x_a0 = none ∧ EoCases.__eo_typeof.case_57 x_a0 = none ∧ EoCases.__eo_typeof.case_58 x_a0 = none ∧ EoCases.__eo_typeof.case_59 x_a0 = none ∧ EoCases.__eo_typeof.case_60 x_a0 = none ∧ EoCases.__eo_typeof.case_61 x_a0 = none ∧ EoCases.__eo_typeof.case_62 x_a0 = none ∧ EoCases.__eo_typeof.case_63 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_7_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_56_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [] ++ [EoCases.__eo_typeof.case_56 x_a0] ++ [EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_56⟩ using hn_a0
  group_step with try_57_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0] ++ [EoCases.__eo_typeof.case_57 x_a0] ++ [EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_57⟩ using hn_a0 hl_56
  group_step with try_58_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0] ++ [EoCases.__eo_typeof.case_58 x_a0] ++ [EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_58⟩ using hn_a0 hl_56 hl_57
  group_step with try_59_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0] ++ [EoCases.__eo_typeof.case_59 x_a0] ++ [EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_59⟩ using hn_a0 hl_56 hl_57 hl_58
  group_step with try_60_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0] ++ [EoCases.__eo_typeof.case_60 x_a0] ++ [EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_60⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59
  group_step with try_61_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0] ++ [EoCases.__eo_typeof.case_61 x_a0] ++ [EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_61⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60
  group_step with try_62_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0] ++ [EoCases.__eo_typeof.case_62 x_a0] ++ [EoCases.__eo_typeof.case_63 x_a0] from rfl)
    otherwise ⟨hl_62⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61
  group_step with try_63_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0, EoCases.__eo_typeof.case_63 x_a0] = [EoCases.__eo_typeof.case_56 x_a0, EoCases.__eo_typeof.case_57 x_a0, EoCases.__eo_typeof.case_58 x_a0, EoCases.__eo_typeof.case_59 x_a0, EoCases.__eo_typeof.case_60 x_a0, EoCases.__eo_typeof.case_61 x_a0, EoCases.__eo_typeof.case_62 x_a0] ++ [EoCases.__eo_typeof.case_63 x_a0] ++ [] from rfl)
    otherwise ⟨hl_63⟩ using hn_a0 hl_56 hl_57 hl_58 hl_59 hl_60 hl_61 hl_62
  group_none hinv8 hG with ⟨hl_56, hl_57, hl_58, hl_59, hl_60, hl_61, hl_62, hl_63⟩

theorem cases_0_8_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_8_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_64 x_a0 = none ∧ EoCases.__eo_typeof.case_65 x_a0 = none ∧ EoCases.__eo_typeof.case_66 x_a0 = none ∧ EoCases.__eo_typeof.case_67 x_a0 = none ∧ EoCases.__eo_typeof.case_68 x_a0 = none ∧ EoCases.__eo_typeof.case_69 x_a0 = none ∧ EoCases.__eo_typeof.case_70 x_a0 = none ∧ EoCases.__eo_typeof.case_71 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_8_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_64_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [] ++ [EoCases.__eo_typeof.case_64 x_a0] ++ [EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_64⟩ using hn_a0
  group_step with case_65_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0] ++ [EoCases.__eo_typeof.case_65 x_a0] ++ [EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_65⟩ using hn_a0 hl_64
  group_step with case_66_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0] ++ [EoCases.__eo_typeof.case_66 x_a0] ++ [EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_66⟩ using hn_a0 hl_64 hl_65
  group_step with try_67_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0] ++ [EoCases.__eo_typeof.case_67 x_a0] ++ [EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_67⟩ using hn_a0 hl_64 hl_65 hl_66
  group_step with try_68_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0] ++ [EoCases.__eo_typeof.case_68 x_a0] ++ [EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_68⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67
  group_step with try_69_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0] ++ [EoCases.__eo_typeof.case_69 x_a0] ++ [EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_69⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68
  group_step with try_70_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0] ++ [EoCases.__eo_typeof.case_70 x_a0] ++ [EoCases.__eo_typeof.case_71 x_a0] from rfl)
    otherwise ⟨hl_70⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69
  group_step with try_71_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0, EoCases.__eo_typeof.case_71 x_a0] = [EoCases.__eo_typeof.case_64 x_a0, EoCases.__eo_typeof.case_65 x_a0, EoCases.__eo_typeof.case_66 x_a0, EoCases.__eo_typeof.case_67 x_a0, EoCases.__eo_typeof.case_68 x_a0, EoCases.__eo_typeof.case_69 x_a0, EoCases.__eo_typeof.case_70 x_a0] ++ [EoCases.__eo_typeof.case_71 x_a0] ++ [] from rfl)
    otherwise ⟨hl_71⟩ using hn_a0 hl_64 hl_65 hl_66 hl_67 hl_68 hl_69 hl_70
  group_none hinv8 hG with ⟨hl_64, hl_65, hl_66, hl_67, hl_68, hl_69, hl_70, hl_71⟩

theorem cases_0_9_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_9_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_72 x_a0 = none ∧ EoCases.__eo_typeof.case_73 x_a0 = none ∧ EoCases.__eo_typeof.case_74 x_a0 = none ∧ EoCases.__eo_typeof.case_75 x_a0 = none ∧ EoCases.__eo_typeof.case_76 x_a0 = none ∧ EoCases.__eo_typeof.case_77 x_a0 = none ∧ EoCases.__eo_typeof.case_78 x_a0 = none ∧ EoCases.__eo_typeof.case_79 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_9_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_72_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [] ++ [EoCases.__eo_typeof.case_72 x_a0] ++ [EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_72⟩ using hn_a0
  group_step with try_73_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0] ++ [EoCases.__eo_typeof.case_73 x_a0] ++ [EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_73⟩ using hn_a0 hl_72
  group_step with try_74_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0] ++ [EoCases.__eo_typeof.case_74 x_a0] ++ [EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_74⟩ using hn_a0 hl_72 hl_73
  group_step with try_75_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0] ++ [EoCases.__eo_typeof.case_75 x_a0] ++ [EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_75⟩ using hn_a0 hl_72 hl_73 hl_74
  group_step with try_76_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0] ++ [EoCases.__eo_typeof.case_76 x_a0] ++ [EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_76⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75
  group_step with try_77_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0] ++ [EoCases.__eo_typeof.case_77 x_a0] ++ [EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_77⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75 hl_76
  group_step with try_78_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0] ++ [EoCases.__eo_typeof.case_78 x_a0] ++ [EoCases.__eo_typeof.case_79 x_a0] from rfl)
    otherwise ⟨hl_78⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75 hl_76 hl_77
  group_step with try_79_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0, EoCases.__eo_typeof.case_79 x_a0] = [EoCases.__eo_typeof.case_72 x_a0, EoCases.__eo_typeof.case_73 x_a0, EoCases.__eo_typeof.case_74 x_a0, EoCases.__eo_typeof.case_75 x_a0, EoCases.__eo_typeof.case_76 x_a0, EoCases.__eo_typeof.case_77 x_a0, EoCases.__eo_typeof.case_78 x_a0] ++ [EoCases.__eo_typeof.case_79 x_a0] ++ [] from rfl)
    otherwise ⟨hl_79⟩ using hn_a0 hl_72 hl_73 hl_74 hl_75 hl_76 hl_77 hl_78
  group_none hinv8 hG with ⟨hl_72, hl_73, hl_74, hl_75, hl_76, hl_77, hl_78, hl_79⟩

theorem cases_0_10_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_10_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_80 x_a0 = none ∧ EoCases.__eo_typeof.case_81 x_a0 = none ∧ EoCases.__eo_typeof.case_82 x_a0 = none ∧ EoCases.__eo_typeof.case_83 x_a0 = none ∧ EoCases.__eo_typeof.case_84 x_a0 = none ∧ EoCases.__eo_typeof.case_85 x_a0 = none ∧ EoCases.__eo_typeof.case_86 x_a0 = none ∧ EoCases.__eo_typeof.case_87 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_10_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_80_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [] ++ [EoCases.__eo_typeof.case_80 x_a0] ++ [EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_80⟩ using hn_a0
  group_step with try_81_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0] ++ [EoCases.__eo_typeof.case_81 x_a0] ++ [EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_81⟩ using hn_a0 hl_80
  group_step with try_82_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0] ++ [EoCases.__eo_typeof.case_82 x_a0] ++ [EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_82⟩ using hn_a0 hl_80 hl_81
  group_step with try_83_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0] ++ [EoCases.__eo_typeof.case_83 x_a0] ++ [EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_83⟩ using hn_a0 hl_80 hl_81 hl_82
  group_step with try_84_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0] ++ [EoCases.__eo_typeof.case_84 x_a0] ++ [EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_84⟩ using hn_a0 hl_80 hl_81 hl_82 hl_83
  group_step with try_85_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0] ++ [EoCases.__eo_typeof.case_85 x_a0] ++ [EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_85⟩ using hn_a0 hl_80 hl_81 hl_82 hl_83 hl_84
  group_step with try_86_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0] ++ [EoCases.__eo_typeof.case_86 x_a0] ++ [EoCases.__eo_typeof.case_87 x_a0] from rfl)
    otherwise ⟨hl_86⟩ using hn_a0 hl_80 hl_81 hl_82 hl_83 hl_84 hl_85
  group_step with try_87_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0, EoCases.__eo_typeof.case_87 x_a0] = [EoCases.__eo_typeof.case_80 x_a0, EoCases.__eo_typeof.case_81 x_a0, EoCases.__eo_typeof.case_82 x_a0, EoCases.__eo_typeof.case_83 x_a0, EoCases.__eo_typeof.case_84 x_a0, EoCases.__eo_typeof.case_85 x_a0, EoCases.__eo_typeof.case_86 x_a0] ++ [EoCases.__eo_typeof.case_87 x_a0] ++ [] from rfl)
    otherwise ⟨hl_87⟩ using hn_a0 hl_80 hl_81 hl_82 hl_83 hl_84 hl_85 hl_86
  group_none hinv8 hG with ⟨hl_80, hl_81, hl_82, hl_83, hl_84, hl_85, hl_86, hl_87⟩

theorem cases_0_11_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_11_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_88 x_a0 = none ∧ EoCases.__eo_typeof.case_89 x_a0 = none ∧ EoCases.__eo_typeof.case_90 x_a0 = none ∧ EoCases.__eo_typeof.case_91 x_a0 = none ∧ EoCases.__eo_typeof.case_92 x_a0 = none ∧ EoCases.__eo_typeof.case_93 x_a0 = none ∧ EoCases.__eo_typeof.case_94 x_a0 = none ∧ EoCases.__eo_typeof.case_95 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_11_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_88_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [] ++ [EoCases.__eo_typeof.case_88 x_a0] ++ [EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_88⟩ using hn_a0
  group_step with try_89_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0] ++ [EoCases.__eo_typeof.case_89 x_a0] ++ [EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_89⟩ using hn_a0 hl_88
  group_step with try_90_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0] ++ [EoCases.__eo_typeof.case_90 x_a0] ++ [EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_90⟩ using hn_a0 hl_88 hl_89
  group_step with try_91_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0] ++ [EoCases.__eo_typeof.case_91 x_a0] ++ [EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_91⟩ using hn_a0 hl_88 hl_89 hl_90
  group_step with try_92_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0] ++ [EoCases.__eo_typeof.case_92 x_a0] ++ [EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_92⟩ using hn_a0 hl_88 hl_89 hl_90 hl_91
  group_step with try_93_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0] ++ [EoCases.__eo_typeof.case_93 x_a0] ++ [EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_93⟩ using hn_a0 hl_88 hl_89 hl_90 hl_91 hl_92
  group_step with try_94_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0] ++ [EoCases.__eo_typeof.case_94 x_a0] ++ [EoCases.__eo_typeof.case_95 x_a0] from rfl)
    otherwise ⟨hl_94⟩ using hn_a0 hl_88 hl_89 hl_90 hl_91 hl_92 hl_93
  group_step with case_95_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0, EoCases.__eo_typeof.case_95 x_a0] = [EoCases.__eo_typeof.case_88 x_a0, EoCases.__eo_typeof.case_89 x_a0, EoCases.__eo_typeof.case_90 x_a0, EoCases.__eo_typeof.case_91 x_a0, EoCases.__eo_typeof.case_92 x_a0, EoCases.__eo_typeof.case_93 x_a0, EoCases.__eo_typeof.case_94 x_a0] ++ [EoCases.__eo_typeof.case_95 x_a0] ++ [] from rfl)
    otherwise ⟨hl_95⟩ using hn_a0 hl_88 hl_89 hl_90 hl_91 hl_92 hl_93 hl_94
  group_none hinv8 hG with ⟨hl_88, hl_89, hl_90, hl_91, hl_92, hl_93, hl_94, hl_95⟩

theorem cases_0_12_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_12_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_96 x_a0 = none ∧ EoCases.__eo_typeof.case_97 x_a0 = none ∧ EoCases.__eo_typeof.case_98 x_a0 = none ∧ EoCases.__eo_typeof.case_99 x_a0 = none ∧ EoCases.__eo_typeof.case_100 x_a0 = none ∧ EoCases.__eo_typeof.case_101 x_a0 = none ∧ EoCases.__eo_typeof.case_102 x_a0 = none ∧ EoCases.__eo_typeof.case_103 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_12_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with case_96_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [] ++ [EoCases.__eo_typeof.case_96 x_a0] ++ [EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_96⟩ using hn_a0
  group_step with case_97_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0] ++ [EoCases.__eo_typeof.case_97 x_a0] ++ [EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_97⟩ using hn_a0 hl_96
  group_step with case_98_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0] ++ [EoCases.__eo_typeof.case_98 x_a0] ++ [EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_98⟩ using hn_a0 hl_96 hl_97
  group_step with try_99_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0] ++ [EoCases.__eo_typeof.case_99 x_a0] ++ [EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_99⟩ using hn_a0 hl_96 hl_97 hl_98
  group_step with try_100_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0] ++ [EoCases.__eo_typeof.case_100 x_a0] ++ [EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_100⟩ using hn_a0 hl_96 hl_97 hl_98 hl_99
  group_step with try_101_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0] ++ [EoCases.__eo_typeof.case_101 x_a0] ++ [EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_101⟩ using hn_a0 hl_96 hl_97 hl_98 hl_99 hl_100
  group_step with try_102_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0] ++ [EoCases.__eo_typeof.case_102 x_a0] ++ [EoCases.__eo_typeof.case_103 x_a0] from rfl)
    otherwise ⟨hl_102⟩ using hn_a0 hl_96 hl_97 hl_98 hl_99 hl_100 hl_101
  group_step with try_103_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0, EoCases.__eo_typeof.case_103 x_a0] = [EoCases.__eo_typeof.case_96 x_a0, EoCases.__eo_typeof.case_97 x_a0, EoCases.__eo_typeof.case_98 x_a0, EoCases.__eo_typeof.case_99 x_a0, EoCases.__eo_typeof.case_100 x_a0, EoCases.__eo_typeof.case_101 x_a0, EoCases.__eo_typeof.case_102 x_a0] ++ [EoCases.__eo_typeof.case_103 x_a0] ++ [] from rfl)
    otherwise ⟨hl_103⟩ using hn_a0 hl_96 hl_97 hl_98 hl_99 hl_100 hl_101 hl_102
  group_none hinv8 hG with ⟨hl_96, hl_97, hl_98, hl_99, hl_100, hl_101, hl_102, hl_103⟩

theorem cases_0_13_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_13_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_104 x_a0 = none ∧ EoCases.__eo_typeof.case_105 x_a0 = none ∧ EoCases.__eo_typeof.case_106 x_a0 = none ∧ EoCases.__eo_typeof.case_107 x_a0 = none ∧ EoCases.__eo_typeof.case_108 x_a0 = none ∧ EoCases.__eo_typeof.case_109 x_a0 = none ∧ EoCases.__eo_typeof.case_110 x_a0 = none ∧ EoCases.__eo_typeof.case_111 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_13_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with try_104_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [] ++ [EoCases.__eo_typeof.case_104 x_a0] ++ [EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_104⟩ using hn_a0
  group_step with try_105_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0] ++ [EoCases.__eo_typeof.case_105 x_a0] ++ [EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_105⟩ using hn_a0 hl_104
  group_step with try_106_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0] ++ [EoCases.__eo_typeof.case_106 x_a0] ++ [EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_106⟩ using hn_a0 hl_104 hl_105
  group_step with try_107_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0] ++ [EoCases.__eo_typeof.case_107 x_a0] ++ [EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_107⟩ using hn_a0 hl_104 hl_105 hl_106
  group_step with try_108_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0] ++ [EoCases.__eo_typeof.case_108 x_a0] ++ [EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_108⟩ using hn_a0 hl_104 hl_105 hl_106 hl_107
  group_step with try_109_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0] ++ [EoCases.__eo_typeof.case_109 x_a0] ++ [EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_109⟩ using hn_a0 hl_104 hl_105 hl_106 hl_107 hl_108
  group_step with try_110_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0] ++ [EoCases.__eo_typeof.case_110 x_a0] ++ [EoCases.__eo_typeof.case_111 x_a0] from rfl)
    otherwise ⟨hl_110⟩ using hn_a0 hl_104 hl_105 hl_106 hl_107 hl_108 hl_109
  group_step with try_111_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0, EoCases.__eo_typeof.case_111 x_a0] = [EoCases.__eo_typeof.case_104 x_a0, EoCases.__eo_typeof.case_105 x_a0, EoCases.__eo_typeof.case_106 x_a0, EoCases.__eo_typeof.case_107 x_a0, EoCases.__eo_typeof.case_108 x_a0, EoCases.__eo_typeof.case_109 x_a0, EoCases.__eo_typeof.case_110 x_a0] ++ [EoCases.__eo_typeof.case_111 x_a0] ++ [] from rfl)
    otherwise ⟨hl_111⟩ using hn_a0 hl_104 hl_105 hl_106 hl_107 hl_108 hl_109 hl_110
  group_none hinv8 hG with ⟨hl_104, hl_105, hl_106, hl_107, hl_108, hl_109, hl_110, hl_111⟩

theorem cases_0_14_eo__24eo_5ftypeof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_14_eo__24eo_5ftypeof s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof.case_112 x_a0 = none ∧ EoCases.__eo_typeof.case_113 x_a0 = none ∧ EoCases.__eo_typeof.case_114 x_a0 = none ∧ EoCases.__eo_typeof.case_115 x_a0 = none ∧ EoCases.__eo_typeof.case_116 x_a0 = none ∧ EoCases.__eo_typeof.case_117 x_a0 = none ∧ EoCases.__eo_typeof.case_118 x_a0 = none ∧ EoCases.__eo_typeof.case_119 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_14_eo__24eo_5ftypeof
  have hG := Store.Grows.refl s
  group_step with case_112_eo__24eo_5ftypeof_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [] ++ [EoCases.__eo_typeof.case_112 x_a0] ++ [EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_112⟩ using hn_a0
  group_step with try_113_eo__24eo_5ftypeof_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0] ++ [EoCases.__eo_typeof.case_113 x_a0] ++ [EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_113⟩ using hn_a0 hl_112
  group_step with try_114_eo__24eo_5ftypeof_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0] ++ [EoCases.__eo_typeof.case_114 x_a0] ++ [EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_114⟩ using hn_a0 hl_112 hl_113
  group_step with try_115_eo__24eo_5ftypeof_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0] ++ [EoCases.__eo_typeof.case_115 x_a0] ++ [EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_115⟩ using hn_a0 hl_112 hl_113 hl_114
  group_step with try_116_eo__24eo_5ftypeof_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0] ++ [EoCases.__eo_typeof.case_116 x_a0] ++ [EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_116⟩ using hn_a0 hl_112 hl_113 hl_114 hl_115
  group_step with try_117_eo__24eo_5ftypeof_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0] ++ [EoCases.__eo_typeof.case_117 x_a0] ++ [EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_117⟩ using hn_a0 hl_112 hl_113 hl_114 hl_115 hl_116
  group_step with try_118_eo__24eo_5ftypeof_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0] ++ [EoCases.__eo_typeof.case_118 x_a0] ++ [EoCases.__eo_typeof.case_119 x_a0] from rfl)
    otherwise ⟨hl_118⟩ using hn_a0 hl_112 hl_113 hl_114 hl_115 hl_116 hl_117
  group_step with try_119_eo__24eo_5ftypeof_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0, EoCases.__eo_typeof.case_119 x_a0] = [EoCases.__eo_typeof.case_112 x_a0, EoCases.__eo_typeof.case_113 x_a0, EoCases.__eo_typeof.case_114 x_a0, EoCases.__eo_typeof.case_115 x_a0, EoCases.__eo_typeof.case_116 x_a0, EoCases.__eo_typeof.case_117 x_a0, EoCases.__eo_typeof.case_118 x_a0] ++ [EoCases.__eo_typeof.case_119 x_a0] ++ [] from rfl)
    otherwise ⟨hl_119⟩ using hn_a0 hl_112 hl_113 hl_114 hl_115 hl_116 hl_117 hl_118
  group_none hinv8 hG with ⟨hl_112, hl_113, hl_114, hl_115, hl_116, hl_117, hl_118, hl_119⟩

end pathos_compiled_checker
