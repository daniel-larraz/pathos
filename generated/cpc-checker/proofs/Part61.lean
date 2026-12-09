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

theorem case_0_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_0 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_0
  store_step with CtorSpec.eo__24eoo_5f_2d_2e2.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_0
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24poly_5fneg s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__get_arith_poly_norm.case_0 using hn_a0 hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 0 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_0 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__24eoo_5f_2d_2e2 as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.__eoo_neg_2) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_1 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_1
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm_5fsummands s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv5 s5 v10 v9
  store_step with ih.eo__24poly_5fsum s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 hinv6 s6 v11
  case_done hinv7 hG with h_v12 in EoCases.__get_arith_poly_norm.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_1_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_1 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.plus) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_1
  · simp only [ite_true]
    exact case_1_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_2 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_2
  store_step with CtorSpec.eo__2d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_2
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24poly_5fneg s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24poly_5fadd s4 v7 v9 _ _ hinv4 h64 (hG.rem hrem) h_v7 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 hinv4 s4 v7 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_arith_poly_norm.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 2 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_2_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_2 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.neg) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_2
  · simp only [ite_true]
    exact case_2_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_3 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_3
  store_step with CtorSpec.eo__2a.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_3
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24poly_5fmul s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__get_arith_poly_norm.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 3 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_3_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_3 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.mult) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_3
  · simp only [ite_true]
    exact case_3_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_4 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_4
  store_step with CtorSpec.eo__2f.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_4
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_to_q s1 e_v7 (by rw [he_v7]; rfl) h_v2 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_is_q s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  have h_ite_v15 := (show if_0_eo__24get_5farith_5fpoly_5fnorm s3 v8 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24get_5farith_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_to_q s3 e_v9 (by rw [he_v9]; rfl) h_v2 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 he_v9 e_v9 v8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s4 _ hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 h_v5 h_v9 dropping
      replace h_v11 := Represents.rep_of_eq h_v11 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_eq s5 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv5 h64 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v9 he_v12 e_v12 v11 v9
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_not s6 e_v13 (by rw [he_v13]; rfl) h_v12 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 e_v13 v12
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_9 h_v13)
    · ite_branch hbv_9
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_9 h_v14)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v15 h_v8 hinv3 s3 v8
  have h_ite_v43 := (show if_2_eo__24get_5farith_5fpoly_5fnorm s4 v15 v2 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24get_5farith_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      store_step with CtorSpec.eo__40_40mon.constant s4 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_v15 v15
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v5 h_v16 dropping
      store_step with Store.apply_rep s6 v16 v17 _ _ hinv6 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v16 h_v17 v16 v17
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s7 _ hinv7 h64 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_v2 h_v5 h_v18 dropping
      replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_to_q s8 e_v21 (by rw [he_v21]; rfl) h_v2 hinv8 h64 as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_v2 h_v5 h_v18 h_v20 dropping he_v21 e_v21
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_rat_div s9 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv9 h64 as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_v2 h_v5 h_v18 dropping h_v20 h_v21 he_v22 e_v22 v20 v21
      store_step with Store.apply_mk_rep s10 v18 v22 _ _ hinv10 h64 h_v18 h_v22 as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v22 v18 v22
      store_step with ih.eo__24get_5farith_5fpoly_5fnorm s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      store_step with ih.eo__24poly_5fmul_5fmon_5fruns s12 v23 v24 _ _ hinv12 h64 (hG.rem hrem) h_v23 h_v24 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 v23 v24
      store_step with ih.eo__24poly_5fsum s13 v25 _ hinv13 h64 (hG.rem hrem) h_v25 as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 v25
      ite_done hinv14 hG with (eo_ite_true_rep _ hx_16 h_v26)
    · ite_branch hbv_16
      store_step with CtorSpec.eo__40_40poly.constant s4 hinv4 h64 as ⟨v27, s5, hinv5, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v15 v15
      store_step with CtorSpec.eo__40_40mon.constant s5 hinv5 h64 as ⟨v28, s6, hinv6, h_v28⟩ growing hG carrying h_v2 h_v5 h_v27 dropping
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v29, s7, hinv7, h_v29⟩ growing hG carrying h_v2 h_v5 h_v27 h_v28 dropping hinv6 s6
      store_step with CtorSpec.eo__2f.constant s7 hinv7 h64 as ⟨v30, s8, hinv8, h_v30⟩ growing hG carrying h_v2 h_v5 h_v27 h_v28 h_v29 dropping hinv7 s7
      store_step with Store.apply_rep s8 v30 v5 _ _ hinv8 h64 h_v30 h_v5 (by ns_tac) (by ns_tac) as ⟨v31, s9, hinv9, h_v31⟩ growing hG carrying h_v2 h_v27 h_v28 h_v29 dropping h_v30 h_v5 hinv8 s8 v30 v5
      store_step with Store.apply_rep s9 v31 v2 _ _ hinv9 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s10, hinv10, h_v32⟩ growing hG carrying h_v27 h_v28 h_v29 dropping h_v2 h_v31 hinv9 s9 v2 v31
      store_step with Store.apply_rep s10 v29 v32 _ _ hinv10 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying h_v27 h_v28 dropping h_v29 h_v32 hinv10 s10 v29 v32
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s11 hinv11 h64 as ⟨v34, s12, hinv12, h_v34⟩ growing hG carrying h_v27 h_v28 h_v33 dropping hinv11 s11
      store_step with Store.apply_rep s12 v33 v34 _ _ hinv12 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s13, hinv13, h_v35⟩ growing hG carrying h_v27 h_v28 dropping h_v33 h_v34 hinv12 s12 v33 v34
      store_step with Store.apply_rep s13 v28 v35 _ _ hinv13 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_v27 dropping h_v28 h_v35 hinv13 s13 v28 v35
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s14 _ hinv14 h64 as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_v27 h_v36 dropping hinv14 s14
      replace h_v38 := Represents.rep_of_eq h_v38 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      store_step with Store.apply_rep s15 v36 v38 _ _ hinv15 h64 h_v36 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_v27 dropping h_v36 h_v38 hinv15 s15 v36 v38
      store_step with Store.apply_rep s16 v27 v39 _ _ hinv16 h64 h_v27 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying dropping h_v27 h_v39 hinv16 s16 v27 v39
      store_step with CtorSpec.eo__40_40poly_2ezero.constant s17 hinv17 h64 as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_v40 dropping hinv17 s17
      store_step with Store.apply_rep s18 v40 v41 _ _ hinv18 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying dropping h_v40 h_v41 hinv18 s18 v40 v41
      ite_done hinv19 hG with (eo_ite_false_rep _ hx_16 h_v42)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v43 as ⟨v43, s5, hinv5, h_v43⟩ growing hG carrying dropping h_ite_v43 h_v15 h_v2 h_v5 hinv4 s4 v15 v2 v5
  case_done hinv5 hG with h_v43 in EoCases.__get_arith_poly_norm.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 4 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_4_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_4 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_4
  · simp only [ite_true]
    exact case_4_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_5_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_5 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_5
  store_step with CtorSpec.eo__2f_5ftotal.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_5
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_to_q s1 e_v7 (by rw [he_v7]; rfl) h_v2 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_is_q s2 e_v8 (by rw [he_v8]; rfl) h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  have h_ite_v15 := (show if_3_eo__24get_5farith_5fpoly_5fnorm s3 v8 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24get_5farith_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_to_q s3 e_v9 (by rw [he_v9]; rfl) h_v2 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 he_v9 e_v9 v8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s4 _ hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 h_v5 h_v9 dropping
      replace h_v11 := Represents.rep_of_eq h_v11 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v12, he_v12⟩
      store_step with Store.builtin_spec_eq s5 e_v12 (by rw [he_v12]; rfl) h_v9 h_v11 hinv5 h64 as ⟨v12, s6, hinv6, h_v12⟩ growing hG carrying h_v2 h_v5 dropping h_v11 h_v9 he_v12 e_v12 v11 v9
      step as ⟨e_v13, he_v13⟩
      store_step with Store.builtin_spec_not s6 e_v13 (by rw [he_v13]; rfl) h_v12 hinv6 h64 as ⟨v13, s7, hinv7, h_v13⟩ growing hG carrying h_v2 h_v5 dropping h_v12 he_v13 e_v13 v12
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_9 h_v13)
    · ite_branch hbv_9
      store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v14, s4, hinv4, h_v14⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      ite_done hinv4 hG with (eo_ite_false_rep _ hx_9 h_v14)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v15 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 dropping h_ite_v15 h_v8 hinv3 s3 v8
  have h_ite_v43 := (show if_5_eo__24get_5farith_5fpoly_5fnorm s4 v15 v2 v5 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24get_5farith_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      store_step with CtorSpec.eo__40_40mon.constant s4 hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 dropping h_v15 v15
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v5 h_v16 dropping
      store_step with Store.apply_rep s6 v16 v17 _ _ hinv6 h64 h_v16 h_v17 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 dropping h_v16 h_v17 v16 v17
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s7 _ hinv7 h64 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_v2 h_v5 h_v18 dropping
      replace h_v20 := Represents.rep_of_eq h_v20 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v21, he_v21⟩
      store_step with Store.builtin_spec_to_q s8 e_v21 (by rw [he_v21]; rfl) h_v2 hinv8 h64 as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_v2 h_v5 h_v18 h_v20 dropping he_v21 e_v21
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_rat_div s9 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv9 h64 as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_v2 h_v5 h_v18 dropping h_v20 h_v21 he_v22 e_v22 v20 v21
      store_step with Store.apply_mk_rep s10 v18 v22 _ _ hinv10 h64 h_v18 h_v22 as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_v2 h_v5 dropping h_v18 h_v22 v18 v22
      store_step with ih.eo__24get_5farith_5fpoly_5fnorm s11 v5 _ hinv11 h64 (hG.rem hrem) h_v5 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_v2 h_v5 h_v23 dropping
      store_step with ih.eo__24poly_5fmul_5fmon_5fruns s12 v23 v24 _ _ hinv12 h64 (hG.rem hrem) h_v23 h_v24 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_v2 h_v5 dropping h_v23 h_v24 v23 v24
      store_step with ih.eo__24poly_5fsum s13 v25 _ hinv13 h64 (hG.rem hrem) h_v25 as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_v2 h_v5 dropping h_v25 v25
      ite_done hinv14 hG with (eo_ite_true_rep _ hx_16 h_v26)
    · ite_branch hbv_16
      store_step with CtorSpec.eo__40_40poly.constant s4 hinv4 h64 as ⟨v27, s5, hinv5, h_v27⟩ growing hG carrying h_v2 h_v5 dropping h_v15 v15
      store_step with CtorSpec.eo__40_40mon.constant s5 hinv5 h64 as ⟨v28, s6, hinv6, h_v28⟩ growing hG carrying h_v2 h_v5 h_v27 dropping
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v29, s7, hinv7, h_v29⟩ growing hG carrying h_v2 h_v5 h_v27 h_v28 dropping hinv6 s6
      store_step with CtorSpec.eo__2f_5ftotal.constant s7 hinv7 h64 as ⟨v30, s8, hinv8, h_v30⟩ growing hG carrying h_v2 h_v5 h_v27 h_v28 h_v29 dropping hinv7 s7
      store_step with Store.apply_rep s8 v30 v5 _ _ hinv8 h64 h_v30 h_v5 (by ns_tac) (by ns_tac) as ⟨v31, s9, hinv9, h_v31⟩ growing hG carrying h_v2 h_v27 h_v28 h_v29 dropping h_v30 h_v5 hinv8 s8 v30 v5
      store_step with Store.apply_rep s9 v31 v2 _ _ hinv9 h64 h_v31 h_v2 (by ns_tac) (by ns_tac) as ⟨v32, s10, hinv10, h_v32⟩ growing hG carrying h_v27 h_v28 h_v29 dropping h_v2 h_v31 hinv9 s9 v2 v31
      store_step with Store.apply_rep s10 v29 v32 _ _ hinv10 h64 h_v29 h_v32 (by ns_tac) (by ns_tac) as ⟨v33, s11, hinv11, h_v33⟩ growing hG carrying h_v27 h_v28 dropping h_v29 h_v32 hinv10 s10 v29 v32
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s11 hinv11 h64 as ⟨v34, s12, hinv12, h_v34⟩ growing hG carrying h_v27 h_v28 h_v33 dropping hinv11 s11
      store_step with Store.apply_rep s12 v33 v34 _ _ hinv12 h64 h_v33 h_v34 (by ns_tac) (by ns_tac) as ⟨v35, s13, hinv13, h_v35⟩ growing hG carrying h_v27 h_v28 dropping h_v33 h_v34 hinv12 s12 v33 v34
      store_step with Store.apply_rep s13 v28 v35 _ _ hinv13 h64 h_v28 h_v35 (by ns_tac) (by ns_tac) as ⟨v36, s14, hinv14, h_v36⟩ growing hG carrying h_v27 dropping h_v28 h_v35 hinv13 s13 v28 v35
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s14 _ hinv14 h64 as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_v27 h_v36 dropping hinv14 s14
      replace h_v38 := Represents.rep_of_eq h_v38 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      store_step with Store.apply_rep s15 v36 v38 _ _ hinv15 h64 h_v36 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_v27 dropping h_v36 h_v38 hinv15 s15 v36 v38
      store_step with Store.apply_rep s16 v27 v39 _ _ hinv16 h64 h_v27 h_v39 (by ns_tac) (by ns_tac) as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying dropping h_v27 h_v39 hinv16 s16 v27 v39
      store_step with CtorSpec.eo__40_40poly_2ezero.constant s17 hinv17 h64 as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_v40 dropping hinv17 s17
      store_step with Store.apply_rep s18 v40 v41 _ _ hinv18 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying dropping h_v40 h_v41 hinv18 s18 v40 v41
      ite_done hinv19 hG with (eo_ite_false_rep _ hx_16 h_v42)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v43 as ⟨v43, s5, hinv5, h_v43⟩ growing hG carrying dropping h_ite_v43 h_v15 h_v2 h_v5 hinv4 s4 v15 v2 v5
  case_done hinv5 hG with h_v43 in EoCases.__get_arith_poly_norm.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 5 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_5_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_5_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_5 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2f_5ftotal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.qdiv_total) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_5
  · simp only [ite_true]
    exact case_5_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_6_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_6 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm.case_6
  store_step with CtorSpec.eo_to_5freal.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm.case_6
  case_again hinv1 hG with h_v2 in EoCases.__get_arith_poly_norm.case_6 using hn_a0 hn_v1 hn_v2

/-- Case 6 of `$get_arith_poly_norm`, called behind the test of its first pattern. -/
theorem try_6_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_6_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_6 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24get_5farith_5fpoly_5fnorm
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5freal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_real) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm.case_6
  · simp only [ite_true]
    exact case_6_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_7_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arith_poly_norm.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__get_arith_poly_norm.case_7 x_a0 = some (__get_arith_poly_norm y0)
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_to_q s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_is_q s1 e_v1 (by rw [he_v1]; rfl) h_v0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 he_v1 hinv1 e_v1 s1 v0
  have h_ite_v30 := (show if_7_eo__24get_5farith_5fpoly_5fnorm s2 v1 a0 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_7_eo__24get_5farith_5fpoly_5fnorm
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v1 with ⟨hx_2, hbv_2⟩ | ⟨hx_2, hbv_2⟩ | ⟨hx_2, hbv_2⟩
    · ite_branch hbv_2
      step as ⟨e_v2, he_v2⟩
      store_step with Store.builtin_spec_to_q s2 e_v2 (by rw [he_v2]; rfl) h_a0 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 dropping h_v1 he_v2 e_v2 v1
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s3 _ hinv3 h64 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_a0 h_v2 dropping
      replace h_v4 := Represents.rep_of_eq h_v4 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v5, he_v5⟩
      store_step with Store.builtin_spec_is_eq s4 e_v5 (by rw [he_v5]; rfl) h_v2 h_v4 hinv4 h64 as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_a0 dropping h_v2 h_v4 he_v5 e_v5 v2 v4
      have h_ite_v16 := (show if_6_eo__24get_5farith_5fpoly_5fnorm s5 v5 a0 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_6_eo__24get_5farith_5fpoly_5fnorm
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s5
        rcases Store.boolean_value_term h_v5 with ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩ | ⟨hx_6, hbv_6⟩
        · ite_branch hbv_6
          store_step with CtorSpec.eo__40_40poly_2ezero.constant s5 hinv5 h64 as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying h_a0 dropping h_v5 v5
          ite_done hinv6 hG with (eo_ite_true_rep _ hx_6 h_v6)
        · ite_branch hbv_6
          store_step with CtorSpec.eo__40_40poly.constant s5 hinv5 h64 as ⟨v7, s6, hinv6, h_v7⟩ growing hG carrying h_a0 dropping h_v5 v5
          store_step with CtorSpec.eo__40_40mon.constant s6 hinv6 h64 as ⟨v8, s7, hinv7, h_v8⟩ growing hG carrying h_a0 h_v7 dropping
          store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s7 hinv7 h64 as ⟨v9, s8, hinv8, h_v9⟩ growing hG carrying h_a0 h_v7 h_v8 dropping
          store_step with Store.apply_rep s8 v8 v9 _ _ hinv8 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s9, hinv9, h_v10⟩ growing hG carrying h_a0 h_v7 dropping h_v8 h_v9 v8 v9
          step as ⟨e_v11, he_v11⟩
          store_step with Store.builtin_spec_to_q s9 e_v11 (by rw [he_v11]; rfl) h_a0 hinv9 h64 as ⟨v11, s10, hinv10, h_v11⟩ growing hG carrying h_a0 h_v7 h_v10 dropping he_v11 e_v11
          store_step with Store.apply_mk_rep s10 v10 v11 _ _ hinv10 h64 h_v10 h_v11 as ⟨v12, s11, hinv11, h_v12⟩ growing hG carrying h_a0 h_v7 dropping h_v10 h_v11 v10 v11
          store_step with Store.apply_mk_rep s11 v7 v12 _ _ hinv11 h64 h_v7 h_v12 as ⟨v13, s12, hinv12, h_v13⟩ growing hG carrying h_a0 dropping h_v12 h_v7 v12 v7
          store_step with CtorSpec.eo__40_40poly_2ezero.constant s12 hinv12 h64 as ⟨v14, s13, hinv13, h_v14⟩ growing hG carrying h_a0 h_v13 dropping
          store_step with Store.apply_mk_rep s13 v13 v14 _ _ hinv13 h64 h_v13 h_v14 as ⟨v15, s14, hinv14, h_v15⟩ growing hG carrying h_a0 dropping h_v13 h_v14 v13 v14
          ite_done hinv14 hG with (eo_ite_false_rep _ hx_6 h_v15)
        · ite_branch hbv_6
          ite_stuck hinv5 hG with hx_6)
      store_step with h_ite_v16 as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a0 dropping h_ite_v16 h_v5 v5
      ite_done hinv6 hG with (eo_ite_true_rep _ hx_2 h_v16)
    · ite_branch hbv_2
      store_step with CtorSpec.eo__40_40poly.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 dropping h_v1 v1
      store_step with CtorSpec.eo__40_40mon.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v17 dropping
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s4 hinv4 h64 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_a0 h_v17 h_v18 dropping hinv4 s4
      store_step with Store.apply_rep s5 v19 a0 _ _ hinv5 h64 h_v19 h_a0 (by ns_tac) (by ns_tac) as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v17 h_v18 dropping h_a0 h_v19 hinv5 s5 v19
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s6 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v17 h_v18 h_v20 dropping hinv6 s6
      store_step with Store.apply_rep s7 v20 v21 _ _ hinv7 h64 h_v20 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v17 h_v18 dropping h_v20 h_v21 hinv7 s7 v20 v21
      store_step with Store.apply_rep s8 v18 v22 _ _ hinv8 h64 h_v18 h_v22 (by ns_tac) (by ns_tac) as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v17 dropping h_v18 h_v22 hinv8 s8 v18 v22
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s9 _ hinv9 h64 as ⟨v25, s10, hinv10, h_v25⟩ growing hG carrying h_v17 h_v23 dropping hinv9 s9
      replace h_v25 := Represents.rep_of_eq h_v25 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      store_step with Store.apply_rep s10 v23 v25 _ _ hinv10 h64 h_v23 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s11, hinv11, h_v26⟩ growing hG carrying h_v17 dropping h_v23 h_v25 hinv10 s10 v23 v25
      store_step with Store.apply_rep s11 v17 v26 _ _ hinv11 h64 h_v17 h_v26 (by ns_tac) (by ns_tac) as ⟨v27, s12, hinv12, h_v27⟩ growing hG carrying dropping h_v17 h_v26 hinv11 s11 v17 v26
      store_step with CtorSpec.eo__40_40poly_2ezero.constant s12 hinv12 h64 as ⟨v28, s13, hinv13, h_v28⟩ growing hG carrying h_v27 dropping hinv12 s12
      store_step with Store.apply_rep s13 v27 v28 _ _ hinv13 h64 h_v27 h_v28 (by ns_tac) (by ns_tac) as ⟨v29, s14, hinv14, h_v29⟩ growing hG carrying dropping h_v27 h_v28 hinv13 s13 v27 v28
      ite_done hinv14 hG with (eo_ite_false_rep _ hx_2 h_v29)
    · ite_branch hbv_2
      ite_stuck hinv2 hG with hx_2)
  store_step with h_ite_v30 as ⟨v30, s3, hinv3, h_v30⟩ growing hG carrying dropping h_a0 h_ite_v30 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v30 in EoCases.__get_arith_poly_norm.case_7 using hn_a0

/-- logos's `__get_arith_poly_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5farith_5fpoly_5fnorm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_arith_poly_norm x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0, EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_arith_poly_norm
  unfold EoCases.__get_arith_poly_norm.case_0 EoCases.__get_arith_poly_norm.case_1 EoCases.__get_arith_poly_norm.case_2 EoCases.__get_arith_poly_norm.case_3 EoCases.__get_arith_poly_norm.case_4 EoCases.__get_arith_poly_norm.case_5 EoCases.__get_arith_poly_norm.case_6 EoCases.__get_arith_poly_norm.case_7
  logos_eq

theorem step_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__get_arith_poly_norm x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __get_arith_poly_norm x_a0 = __get_arith_poly_norm y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5farith_5fpoly_5fnorm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  round_step with try_0_eo__24get_5farith_5fpoly_5fnorm_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 hbud using hn_a0
  round_step with try_1_eo__24get_5farith_5fpoly_5fnorm_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 hbud using hn_a0 hc0
  round_step with try_2_eo__24get_5farith_5fpoly_5fnorm_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1
  round_step with try_3_eo__24get_5farith_5fpoly_5fnorm_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2
  round_step with try_4_eo__24get_5farith_5fpoly_5fnorm_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc4⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2 hc3
  round_step with try_5_eo__24get_5farith_5fpoly_5fnorm_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc5⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2 hc3 hc4
  round_step with try_6_eo__24get_5farith_5fpoly_5fnorm_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc6⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5
  round_step with case_7_eo__24get_5farith_5fpoly_5fnorm_spec n ih s8 a0 x_a0 hinv8 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s9, hinv9, hc7⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  round_stuck hinv9 hG using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 in EoCases.__get_arith_poly_norm.case_0 EoCases.__get_arith_poly_norm.case_1 EoCases.__get_arith_poly_norm.case_2 EoCases.__get_arith_poly_norm.case_3 EoCases.__get_arith_poly_norm.case_4 EoCases.__get_arith_poly_norm.case_5 EoCases.__get_arith_poly_norm.case_6 EoCases.__get_arith_poly_norm.case_7

theorem body_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_arith_poly_norm x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_arith_poly_norm x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24get_5farith_5fpoly_5fnorm body_eo__24get_5farith_5fpoly_5fnorm_loop
  step with step_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, hnext, hrep0, heq⟩ := hr
      simp only
      have hlen : next.length = 1 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      have hrec := ihl s1.budget (by omega) b0 s1 y0 le_rfl hinv1 (hg1.rem hrem)  hrep0
      unfold body_eo__24get_5farith_5fpoly_5fnorm at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5farith_5fpoly_5fnorm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5farith_5fpoly_5fnorm
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 915#u32 _ [a0] rfl
    (fun s1 => body_eo__24get_5farith_5fpoly_5fnorm s1 a0) (fun s' t => Represents.rep s' t (__get_arith_poly_norm x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_915 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_915 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5farith_5fpoly_5fnorm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_arith_poly_norm_summands.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm_summands.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm_summands.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_arith_poly_norm_summands.case_0
  store_step with CtorSpec.eo__2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_arith_poly_norm_summands.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm_5fsummands s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv5 s5 v10 v9
  case_done hinv6 hG with h_v11 in EoCases.__get_arith_poly_norm_summands.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$get_arith_poly_norm_summands`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_arith_poly_norm_summands.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm_summands.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.plus) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_arith_poly_norm_summands.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5farith_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_arith_poly_norm_summands.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm_summands.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5farith_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24get_5farith_5fpoly_5fnorm s1 a0 _ hinv1 h64 (hG.rem hrem) h_a0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_v0 dropping h_a0 hinv1 s1
  store_step with Store.apply_mk_rep s2 v0 v1 _ _ hinv2 h64 h_v0 h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v0 h_v1 hinv2 s2 v0 v1
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v2 dropping hinv3 s3
  store_step with Store.apply_mk_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv4 s4 v2 v3
  case_done hinv5 hG with h_v4 in EoCases.__get_arith_poly_norm_summands.case_1 using hn_a0

/-- logos's `__get_arith_poly_norm_summands` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5farith_5fpoly_5fnorm_5fsummands.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_arith_poly_norm_summands x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_arith_poly_norm_summands.case_0 x_a0, EoCases.__get_arith_poly_norm_summands.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_arith_poly_norm_summands
  unfold EoCases.__get_arith_poly_norm_summands.case_0 EoCases.__get_arith_poly_norm_summands.case_1
  logos_eq

theorem body_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5farith_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_arith_poly_norm_summands x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5farith_5fpoly_5fnorm_5fsummands.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5farith_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__get_arith_poly_norm_summands.case_0 EoCases.__get_arith_poly_norm_summands.case_1

theorem eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5farith_5fpoly_5fnorm_5fsummands.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5farith_5fpoly_5fnorm_5fsummands
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5farith_5fpoly_5fnorm_5fsummands s1 a0) (fun s' t => Represents.rep s' t (__get_arith_poly_norm_summands x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_0
  store_step with CtorSpec.eo_bvneg.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__get_bv_poly_norm_rec.case_0
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  store_step with ih.eo__24poly_5fneg s2 v4 _ hinv2 h64 (hG.rem hrem) h_v4 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 hinv2 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__get_bv_poly_norm_rec.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$get_bv_poly_norm_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5fbv_5fpoly_5fnorm_5frec
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_bvneg as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvneg) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_bv_poly_norm_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_1
  store_step with CtorSpec.eo_bvadd.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_bv_poly_norm_rec.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5fsummands s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv5 s5 v10 v9
  store_step with ih.eo__24poly_5fsum s6 v11 _ hinv6 h64 (hG.rem hrem) h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 hinv6 s6 v11
  case_done hinv7 hG with h_v12 in EoCases.__get_bv_poly_norm_rec.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$get_bv_poly_norm_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24get_5fbv_5fpoly_5fnorm_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvadd as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvadd) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_bv_poly_norm_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_2
  store_step with CtorSpec.eo_bvsub.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_bv_poly_norm_rec.case_2
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24poly_5fneg s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 dropping h_v8 hinv3 s3 v8
  store_step with ih.eo__24poly_5fadd s4 v7 v9 _ _ hinv4 h64 (hG.rem hrem) h_v7 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v9 hinv4 s4 v7 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_bv_poly_norm_rec.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 2 of `$get_bv_poly_norm_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24get_5fbv_5fpoly_5fnorm_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvsub as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvsub) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_bv_poly_norm_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_rec.case_3
  store_step with CtorSpec.eo_bvmul.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_bv_poly_norm_rec.case_3
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24poly_5fmul s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__get_bv_poly_norm_rec.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 3 of `$get_bv_poly_norm_rec`, called behind the test of its first pattern. -/
theorem try_3_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24get_5fbv_5fpoly_5fnorm_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvmul as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvmul) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_bv_poly_norm_rec.case_3
  · simp only [ite_true]
    exact case_3_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_rec.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_is_bin s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  have h_ite_v29 := (show if_1_eo__24get_5fbv_5fpoly_5fnorm_5frec s1 v0 a0 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24get_5fbv_5fpoly_5fnorm_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v0 with ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩ | ⟨hx_1, hbv_1⟩
    · ite_branch hbv_1
      step as ⟨e_v1, he_v1⟩
      store_step with Store.builtin_spec_to_z s1 e_v1 (by rw [he_v1]; rfl) h_a0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 he_v1 e_v1 v0
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by rfl) hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v1 dropping
      step as ⟨e_v3, he_v3⟩
      store_step with Store.builtin_spec_is_eq s3 e_v3 (by rw [he_v3]; rfl) h_v1 h_v2 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v1 h_v2 he_v3 e_v3 v1 v2
      have h_ite_v15 := (show if_0_eo__24get_5fbv_5fpoly_5fnorm_5frec s4 v3 a0 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24get_5fbv_5fpoly_5fnorm_5frec
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v3 with ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩
        · ite_branch hbv_4
          store_step with CtorSpec.eo__40_40poly_2ezero.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 dropping h_v3 v3
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_4 h_v4)
        · ite_branch hbv_4
          store_step with CtorSpec.eo__40_40poly.constant s4 hinv4 h64 as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_a0 dropping h_v3 v3
          store_step with CtorSpec.eo__40_40mon.constant s5 hinv5 h64 as ⟨v6, s6, hinv6, h_v6⟩ growing hG carrying h_a0 h_v5 dropping
          store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s6 hinv6 h64 as ⟨v7, s7, hinv7, h_v7⟩ growing hG carrying h_a0 h_v5 h_v6 dropping
          store_step with Store.apply_rep s7 v6 v7 _ _ hinv7 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s8, hinv8, h_v8⟩ growing hG carrying h_a0 h_v5 dropping h_v6 h_v7 v6 v7
          step as ⟨e_v9, he_v9⟩
          store_step with Store.builtin_spec_to_z s8 e_v9 (by rw [he_v9]; rfl) h_a0 hinv8 h64 as ⟨v9, s9, hinv9, h_v9⟩ growing hG carrying h_a0 h_v5 h_v8 dropping he_v9 e_v9
          step as ⟨e_v10, he_v10⟩
          store_step with Store.builtin_spec_to_q s9 e_v10 (by rw [he_v10]; rfl) h_v9 hinv9 h64 as ⟨v10, s10, hinv10, h_v10⟩ growing hG carrying h_a0 h_v5 h_v8 dropping h_v9 he_v10 e_v10 v9
          store_step with Store.apply_mk_rep s10 v8 v10 _ _ hinv10 h64 h_v8 h_v10 as ⟨v11, s11, hinv11, h_v11⟩ growing hG carrying h_a0 h_v5 dropping h_v10 h_v8 v10 v8
          store_step with Store.apply_mk_rep s11 v5 v11 _ _ hinv11 h64 h_v5 h_v11 as ⟨v12, s12, hinv12, h_v12⟩ growing hG carrying h_a0 dropping h_v11 h_v5 v11 v5
          store_step with CtorSpec.eo__40_40poly_2ezero.constant s12 hinv12 h64 as ⟨v13, s13, hinv13, h_v13⟩ growing hG carrying h_a0 h_v12 dropping
          store_step with Store.apply_mk_rep s13 v12 v13 _ _ hinv13 h64 h_v12 h_v13 as ⟨v14, s14, hinv14, h_v14⟩ growing hG carrying h_a0 dropping h_v12 h_v13 v12 v13
          ite_done hinv14 hG with (eo_ite_false_rep _ hx_4 h_v14)
        · ite_branch hbv_4
          ite_stuck hinv4 hG with hx_4)
      store_step with h_ite_v15 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a0 dropping h_ite_v15 h_v3 v3
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_1 h_v15)
    · ite_branch hbv_1
      store_step with CtorSpec.eo__40_40poly.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_a0 dropping h_v0 v0
      store_step with CtorSpec.eo__40_40mon.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_a0 h_v16 dropping
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_a0 h_v16 h_v17 dropping hinv3 s3
      store_step with Store.apply_rep s4 v18 a0 _ _ hinv4 h64 h_v18 h_a0 (by ns_tac) (by ns_tac) as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying h_v16 h_v17 dropping h_a0 h_v18 hinv4 s4 v18
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s5 hinv5 h64 as ⟨v20, s6, hinv6, h_v20⟩ growing hG carrying h_v16 h_v17 h_v19 dropping hinv5 s5
      store_step with Store.apply_rep s6 v19 v20 _ _ hinv6 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v16 h_v17 dropping h_v19 h_v20 hinv6 s6 v19 v20
      store_step with Store.apply_rep s7 v17 v21 _ _ hinv7 h64 h_v17 h_v21 (by ns_tac) (by ns_tac) as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v16 dropping h_v17 h_v21 hinv7 s7 v17 v21
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s8 _ hinv8 h64 as ⟨v24, s9, hinv9, h_v24⟩ growing hG carrying h_v16 h_v22 dropping hinv8 s8
      replace h_v24 := Represents.rep_of_eq h_v24 (y := Eo.Term.Rational (SmtEval.native_mk_rational (1) (1))) (by simp [SmtEval.native_mk_rational])
      store_step with Store.apply_rep s9 v22 v24 _ _ hinv9 h64 h_v22 h_v24 (by ns_tac) (by ns_tac) as ⟨v25, s10, hinv10, h_v25⟩ growing hG carrying h_v16 dropping h_v22 h_v24 hinv9 s9 v22 v24
      store_step with Store.apply_rep s10 v16 v25 _ _ hinv10 h64 h_v16 h_v25 (by ns_tac) (by ns_tac) as ⟨v26, s11, hinv11, h_v26⟩ growing hG carrying dropping h_v16 h_v25 hinv10 s10 v16 v25
      store_step with CtorSpec.eo__40_40poly_2ezero.constant s11 hinv11 h64 as ⟨v27, s12, hinv12, h_v27⟩ growing hG carrying h_v26 dropping hinv11 s11
      store_step with Store.apply_rep s12 v26 v27 _ _ hinv12 h64 h_v26 h_v27 (by ns_tac) (by ns_tac) as ⟨v28, s13, hinv13, h_v28⟩ growing hG carrying dropping h_v26 h_v27 hinv12 s12 v26 v27
      ite_done hinv13 hG with (eo_ite_false_rep _ hx_1 h_v28)
    · ite_branch hbv_1
      ite_stuck hinv1 hG with hx_1)
  store_step with h_ite_v29 as ⟨v29, s2, hinv2, h_v29⟩ growing hG carrying dropping h_a0 h_ite_v29 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v29 in EoCases.__get_bv_poly_norm_rec.case_4 using hn_a0

/-- logos's `__get_bv_poly_norm_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fbv_5fpoly_5fnorm_5frec.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_bv_poly_norm_rec x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0, EoCases.__get_bv_poly_norm_rec.case_4 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_bv_poly_norm_rec
  unfold EoCases.__get_bv_poly_norm_rec.case_0 EoCases.__get_bv_poly_norm_rec.case_1 EoCases.__get_bv_poly_norm_rec.case_2 EoCases.__get_bv_poly_norm_rec.case_3 EoCases.__get_bv_poly_norm_rec.case_4
  logos_eq

theorem body_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_bv_poly_norm_rec x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fbv_5fpoly_5fnorm_5frec.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with try_2_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  case_step with try_3_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2
  case_step with case_4_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3
  body_stuck hinv5 hG using hn_a0 hc0 hc1 hc2 hc3 hc4 in EoCases.__get_bv_poly_norm_rec.case_0 EoCases.__get_bv_poly_norm_rec.case_1 EoCases.__get_bv_poly_norm_rec.case_2 EoCases.__get_bv_poly_norm_rec.case_3 EoCases.__get_bv_poly_norm_rec.case_4

theorem eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fbv_5fpoly_5fnorm_5frec.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5fbv_5fpoly_5fnorm_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 917#u32 _ [a0] rfl
    (fun s1 => body_eo__24get_5fbv_5fpoly_5fnorm_5frec s1 a0) (fun s' t => Represents.rep s' t (__get_bv_poly_norm_rec x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_917 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_917 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_summands.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_summands.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_summands.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_bv_poly_norm_summands.case_0
  store_step with CtorSpec.eo_bvadd.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_bv_poly_norm_summands.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5fsummands s4 v2 _ hinv4 h64 (hG.rem hrem) h_v2 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v9 dropping h_v2 hinv4 s4 v2
  store_step with Store.apply_mk_rep s5 v9 v10 _ _ hinv5 h64 h_v9 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v9 hinv5 s5 v10 v9
  case_done hinv6 hG with h_v11 in EoCases.__get_bv_poly_norm_summands.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$get_bv_poly_norm_summands`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_summands.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_summands.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvadd as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvadd) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_bv_poly_norm_summands.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5fbv_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_bv_poly_norm_summands.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_summands.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5fbv_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24get_5fbv_5fpoly_5fnorm_5frec s1 a0 _ hinv1 h64 (hG.rem hrem) h_a0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_v0 dropping h_a0 hinv1 s1
  store_step with Store.apply_mk_rep s2 v0 v1 _ _ hinv2 h64 h_v0 h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v0 h_v1 hinv2 s2 v0 v1
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s3 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v2 dropping hinv3 s3
  store_step with Store.apply_mk_rep s4 v2 v3 _ _ hinv4 h64 h_v2 h_v3 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v2 h_v3 hinv4 s4 v2 v3
  case_done hinv5 hG with h_v4 in EoCases.__get_bv_poly_norm_summands.case_1 using hn_a0

/-- logos's `__get_bv_poly_norm_summands` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fbv_5fpoly_5fnorm_5fsummands.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_bv_poly_norm_summands x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_bv_poly_norm_summands.case_0 x_a0, EoCases.__get_bv_poly_norm_summands.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_bv_poly_norm_summands
  unfold EoCases.__get_bv_poly_norm_summands.case_0 EoCases.__get_bv_poly_norm_summands.case_1
  logos_eq

theorem body_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5fbv_5fpoly_5fnorm_5fsummands s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_bv_poly_norm_summands x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fbv_5fpoly_5fnorm_5fsummands.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fbv_5fpoly_5fnorm_5fsummands
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__get_bv_poly_norm_summands.case_0 EoCases.__get_bv_poly_norm_summands.case_1

theorem eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fbv_5fpoly_5fnorm_5fsummands.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5fbv_5fpoly_5fnorm_5fsummands
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 918#u32 _ [a0] rfl
    (fun s1 => body_eo__24get_5fbv_5fpoly_5fnorm_5fsummands s1 a0) (fun s' t => Represents.rep s' t (__get_bv_poly_norm_summands x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_918 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_918 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5flambda_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5flambda_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_lambda_type.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_lambda_type.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5flambda_5ftype
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_lambda_type.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_lambda_type.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_lambda_type.case_0
  pat_destruct CtorSpec.eo__24emb_5fVar.destruct h_v5 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__get_lambda_type.case_0
  obtain ⟨hn_v8, hn_v9⟩ := CtorSpec.eo__24emb_5fVar.fields_ne_stuck hinv1 h_v5
  store_step with ih.eo__24get_5flambda_5ftype s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v9 dropping h_a1 h_v2 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v2 v4 v5 v6 v8
  step as ⟨e_v11, he_v11⟩
  store_step with CtorSpec.eo__24emb_5fFunType.construct s2 e_v11 (by rw [he_v11]; exact empty_args) hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v9 h_v10 dropping he_v11 hinv2 e_v11 s2
  store_step with Store.apply_mk_rep s3 v11 v9 _ _ hinv3 h64 h_v11 h_v9 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v10 dropping h_v11 h_v9 hinv3 s3 v11 v9
  store_step with Store.apply_mk_rep s4 v12 v10 _ _ hinv4 h64 h_v12 h_v10 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v10 h_v12 hinv4 s4 v10 v12
  case_done hinv5 hG with h_v13 in EoCases.__get_lambda_type.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9

set_option linter.internalConstructors false in
/-- Case 0 of `$get_lambda_type`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5flambda_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5flambda_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_lambda_type.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_lambda_type.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5flambda_5ftype
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_lambda_type.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5flambda_5ftype_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24get_5flambda_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5flambda_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_lambda_type.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_lambda_type.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5flambda_5ftype
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__get_lambda_type.case_1
  case_done hinv1 hG with h_a1 in EoCases.__get_lambda_type.case_1 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 1 of `$get_lambda_type`, called behind the test of its first pattern. -/
theorem try_1_eo__24get_5flambda_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24get_5flambda_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_lambda_type.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_lambda_type.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24get_5flambda_5ftype
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_lambda_type.case_1
  · simp only [ite_true]
    exact case_1_eo__24get_5flambda_5ftype_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__get_lambda_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5flambda_5ftype.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __get_lambda_type x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_lambda_type.case_0 x_a0 x_a1, EoCases.__get_lambda_type.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __get_lambda_type
  unfold EoCases.__get_lambda_type.case_0 EoCases.__get_lambda_type.case_1
  logos_eq

theorem body_eo__24get_5flambda_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24get_5flambda_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_lambda_type x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5flambda_5ftype.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24get_5flambda_5ftype
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24get_5flambda_5ftype_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24get_5flambda_5ftype_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__get_lambda_type.case_0 EoCases.__get_lambda_type.case_1

theorem eo__24get_5flambda_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5flambda_5ftype.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24get_5flambda_5ftype
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 919#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24get_5flambda_5ftype s1 a0 a1) (fun s' t => Represents.rep s' t (__get_lambda_type x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_919 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_919 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5flambda_5ftype_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fnth_5fvar_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fnth_5fvar_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_nth_var_type.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_nth_var_type.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fnth_5fvar_5ftype
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_nth_var_type.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_nth_var_type.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v5 dropping h_a0 h_v1 h_v2 h_v4 v1 v2 v4
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s1 e_v7 (by rw [he_v7]; rfl) h_v6 h_v5 h_a1 hinv1 h64 (hG.rem hrem) (by not_left_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_a1 h_v5 h_v6 he_v7 hinv1 e_v7 s1 v5 v6
  store_step with ih.eo__24get_5fvar_5ftype s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v7 hinv2 s2 v7
  case_done hinv3 hG with h_v8 in EoCases.__get_nth_var_type.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__get_nth_var_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fnth_5fvar_5ftype.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __get_nth_var_type x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_nth_var_type.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __get_nth_var_type
  unfold EoCases.__get_nth_var_type.case_0
  logos_eq

theorem body_eo__24get_5fnth_5fvar_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24get_5fnth_5fvar_5ftype s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_nth_var_type x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fnth_5fvar_5ftype.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24get_5fnth_5fvar_5ftype
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24get_5fnth_5fvar_5ftype_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__get_nth_var_type.case_0

theorem eo__24get_5fnth_5fvar_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fnth_5fvar_5ftype.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24get_5fnth_5fvar_5ftype
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 920#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24get_5fnth_5fvar_5ftype s1 a0 a1) (fun s' t => Represents.rep s' t (__get_nth_var_type x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_920 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_920 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fnth_5fvar_5ftype_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5funused_5fvars_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5funused_5fvars s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_unused_vars.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_unused_vars.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5funused_5fvars
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  pat_unapply h_a1 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  pat_same v10 v4 with h_v10 h_v4 using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  pat_same v8 v2 with h_v8 h_v2 using hinv else hinv hG in EoCases.__get_unused_vars.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_v5 h_v11 dropping h_a0 h_a1 h_v1 h_v10 h_v2 h_v4 h_v7 h_v8 v1 v10 v2 v4 v7 v8
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v5 h_v11 h_v12 dropping hinv1 s1
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s2 e_v14 (by rw [he_v14]; rfl) h_v13 h_v5 hinv2 h64 (hG.rem hrem) (by not_left_tac) as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v11 h_v12 dropping h_v13 he_v14 hinv2 e_v14 s2 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_minclude n ih.eo__24eo_5fis_5flist_5fnil s3 e_v15 (by rw [he_v15]; rfl) h_v12 h_v14 h_v11 hinv3 h64 (hG.rem hrem) (by not_left_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v5 h_v11 dropping h_v12 h_v14 he_v15 hinv3 e_v15 s3 v12 v14
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v5 h_v11 h_v15 dropping hinv4 s4
  have h_req_v21 := (show requires_0_eo__24get_5funused_5fvars s5 v15 v16 v5 v11 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24get_5funused_5fvars
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v15 v16 with h_v15 h_v16 using hinv5 hG
    req_stuck h_v15 as hq_v15 using hinv5 hG
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v5 h_v11 dropping h_v15 h_v16 hinv5 s5 v15 v16
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v5 h_v11 h_v17 dropping hinv6 s6
    step as ⟨e_v19, he_v19⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s7 e_v19 (by rw [he_v19]; rfl) h_v18 h_v5 hinv7 h64 (hG.rem hrem) (by not_left_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v11 h_v17 dropping h_v18 h_v5 he_v19 hinv7 e_v19 s7 v18 v5
    step as ⟨e_v20, he_v20⟩
    store_step with Store.builtin_spec_list_diff n ih.eo__24eo_5fis_5flist_5fnil s8 e_v20 (by rw [he_v20]; rfl) h_v17 h_v19 h_v11 hinv8 h64 (hG.rem hrem) (by not_left_tac) as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v11 h_v17 h_v19 he_v20 hinv8 e_v20 s8 v11 v17 v19
    req_done hinv9 hG with h_v20 using hq_v15)
  store_step with h_req_v21 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying dropping h_req_v21 h_v11 h_v15 h_v16 h_v5 hinv5 s5 v11 v15 v16 v5
  case_done hinv10 hG with h_v21 in EoCases.__get_unused_vars.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

theorem case_1_eo__24get_5funused_5fvars_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5funused_5fvars s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_unused_vars.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_unused_vars.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5funused_5fvars
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_unused_vars.case_1
  pat_same a1 v2 with h_a1 h_v2 using hinv else hinv hG in EoCases.__get_unused_vars.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v5 dropping h_a0 h_a1 h_v1 h_v2 h_v4 v1 v2 v4
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s1 e_v7 (by rw [he_v7]; rfl) h_v6 h_v5 hinv1 h64 (hG.rem hrem) (by not_left_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v5 h_v6 he_v7 hinv1 e_v7 s1 v5 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_unused_vars.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's fall-through helpers of `__get_unused_vars`, each the program's cases from its first on. -/
theorem eo__24get_5funused_5fvars.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___get_unused_vars x_a0 x_a1 =
      firstSome [EoCases.__get_unused_vars.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___get_unused_vars
  unfold EoCases.__get_unused_vars.case_1
  logos_eq_deep

/-- logos's `__get_unused_vars` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5funused_5fvars.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __get_unused_vars x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_unused_vars.case_0 x_a0 x_a1, EoCases.__get_unused_vars.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __get_unused_vars
  unfold EoCases.__get_unused_vars.case_0
  have hn := eo__24get_5funused_5fvars.helper_1
  logos_eq_deep

theorem body_eo__24get_5funused_5fvars_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24get_5funused_5fvars s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_unused_vars x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5funused_5fvars.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24get_5funused_5fvars
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24get_5funused_5fvars_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24get_5funused_5fvars_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__get_unused_vars.case_0 EoCases.__get_unused_vars.case_1

theorem eo__24get_5funused_5fvars_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5funused_5fvars.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24get_5funused_5fvars
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5funused_5fvars s1 a0 a1) (fun s' t => Represents.rep s' t (__get_unused_vars x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5funused_5fvars_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fvar_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fvar_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_var_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_var_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fvar_5ftype
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fVar.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__get_var_type.case_0
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__24emb_5fVar.fields_ne_stuck hinv h_a0
  case_done hinv hG with h_v2 in EoCases.__get_var_type.case_0 using hn_a0 hn_v1 hn_v2

/-- Case 0 of `$get_var_type`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5fvar_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5fvar_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_var_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_var_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_0_eo__24get_5fvar_5ftype s a0 = case_0_eo__24get_5fvar_5ftype s a0 from by
    unfold try_0_eo__24get_5fvar_5ftype case_0_eo__24get_5fvar_5ftype
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_0_eo__24get_5fvar_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__get_var_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fvar_5ftype.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_var_type x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_var_type.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_var_type
  unfold EoCases.__get_var_type.case_0
  logos_eq

theorem body_eo__24get_5fvar_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5fvar_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_var_type x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fvar_5ftype.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fvar_5ftype
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24get_5fvar_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__get_var_type.case_0

theorem eo__24get_5fvar_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fvar_5ftype.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5fvar_5ftype
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5fvar_5ftype s1 a0) (fun s' t => Represents.rep s' t (__get_var_type x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fvar_5ftype_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_0
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_zero.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_0_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_or as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.or) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_0
  · simp only [ite_true]
    exact case_0_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_1
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_zero.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_1_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_and as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.and) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_1
  · simp only [ite_true]
    exact case_1_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_2
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_2
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_zero.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 2 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_2_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_2
  · simp only [ite_true]
    exact case_2_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_3
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_3
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_zero.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 3 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_3_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_3
  · simp only [ite_true]
    exact case_3_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_4
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__get_zero.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 4 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_4_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_4
  · simp only [ite_true]
    exact case_4_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_5_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_5
  store_step with CtorSpec.eo_bvor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_5
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v5 dropping h_v7 hinv2 s2 v7
  store_step with ih.eo__24eo_5ftypeof s3 v5 _ hinv3 h64 (hG.rem hrem) h_v5 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v5 h_v8 dropping hinv3 s3
  store_step with ih.eo__24bv_5fbitwidth s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v5 h_v8 dropping h_v9 hinv4 s4 v9
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_is_z s5 e_v11 (by rw [he_v11]; rfl) h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v5 h_v8 dropping h_v10 he_v11 hinv5 e_v11 s5 v10
  have h_ite_v25 := (show if_1_eo__24get_5fzero s6 v11 v5 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24get_5fzero
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v11 with ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩ | ⟨hx_12, hbv_12⟩
    · ite_branch hbv_12
      store_step with ih.eo__24eo_5ftypeof s6 v5 _ hinv6 h64 (hG.rem hrem) h_v5 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v5 h_v8 dropping h_v11 v11
      store_step with ih.eo__24bv_5fbitwidth s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v5 h_v8 dropping h_v12 v12
      step as ⟨e_v14, he_v14⟩
      store_step with Store.builtin_spec_is_neg s8 e_v14 (by rw [he_v14]; rfl) h_v13 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_v5 h_v8 dropping h_v13 he_v14 e_v14 v13
      have h_ite_v20 := (show if_0_eo__24get_5fzero s9 v14 v5 ⦃ r s' => s'.Inv ∧ s9.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24get_5fzero
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s9
        rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
        · ite_branch hbv_15
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s9 0#u32 (0) (by rfl) hinv9 h64 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_v5 h_v8 dropping h_v14 v14
          ite_done hinv10 hG with (eo_ite_true_rep _ hx_15 h_v15)
        · ite_branch hbv_15
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s9 2#u32 (2) (by rfl) hinv9 h64 as ⟨v16, s10, hinv10, h_v16⟩ growing hG carrying h_v5 h_v8 dropping h_v14 v14
          store_step with ih.eo__24eo_5ftypeof s10 v5 _ hinv10 h64 (hG.rem hrem) h_v5 as ⟨v17, s11, hinv11, h_v17⟩ growing hG carrying h_v5 h_v8 h_v16 dropping
          store_step with ih.eo__24bv_5fbitwidth s11 v17 _ hinv11 h64 (hG.rem hrem) h_v17 as ⟨v18, s12, hinv12, h_v18⟩ growing hG carrying h_v5 h_v8 h_v16 dropping h_v17 hinv11 s11 v17
          step as ⟨e_v19, he_v19⟩
          store_step with Store.builtin_spec_pow s12 e_v19 (by rw [he_v19]; rfl) h_v16 h_v18 hinv12 h64 as ⟨v19, s13, hinv13, h_v19⟩ growing hG carrying h_v5 h_v8 dropping h_v16 h_v18 he_v19 hinv12 e_v19 s12 v16 v18
          ite_done hinv13 hG with (eo_ite_false_rep _ hx_15 h_v19)
        · ite_branch hbv_15
          ite_stuck hinv9 hG with hx_15)
      store_step with h_ite_v20 as ⟨v20, s10, hinv10, h_v20⟩ growing hG carrying h_v5 h_v8 dropping h_ite_v20 h_v14 v14
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_12 h_v20)
    · ite_branch hbv_12
      store_step with CtorSpec.eo_int_2epow2.constant s6 hinv6 h64 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v5 h_v8 dropping h_v11 v11
      store_step with ih.eo__24eo_5ftypeof s7 v5 _ hinv7 h64 (hG.rem hrem) h_v5 as ⟨v22, s8, hinv8, h_v22⟩ growing hG carrying h_v8 h_v21 dropping h_v5 v5
      store_step with ih.eo__24bv_5fbitwidth s8 v22 _ hinv8 h64 (hG.rem hrem) h_v22 as ⟨v23, s9, hinv9, h_v23⟩ growing hG carrying h_v8 h_v21 dropping h_v22 v22
      store_step with Store.apply_mk_rep s9 v21 v23 _ _ hinv9 h64 h_v21 h_v23 as ⟨v24, s10, hinv10, h_v24⟩ growing hG carrying h_v8 dropping h_v21 h_v23 v21 v23
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_12 h_v24)
    · ite_branch hbv_12
      ite_stuck hinv6 hG with hx_12)
  store_step with h_ite_v25 as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying h_v8 dropping h_ite_v25 h_v11 h_v5 hinv6 s6 v11 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s7 1#u32 (-1) (by rfl) hinv7 h64 as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying h_v8 h_v25 dropping hinv7 s7
  step as ⟨e_v27, he_v27⟩
  store_step with Store.builtin_spec_add s8 e_v27 (by rw [he_v27]; rfl) h_v25 h_v26 hinv8 h64 as ⟨v27, s9, hinv9, h_v27⟩ growing hG carrying h_v8 dropping h_v25 h_v26 he_v27 hinv8 e_v27 s8 v25 v26
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_to_bin s9 e_v28 (by rw [he_v28]; rfl) h_v8 h_v27 hinv9 h64 as ⟨v28, s10, hinv10, h_v28⟩ growing hG carrying dropping h_v27 h_v8 he_v28 hinv9 e_v28 s9 v27 v8
  case_done hinv10 hG with h_v28 in EoCases.__get_zero.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 5 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_5_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_5_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvor as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvor) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_5
  · simp only [ite_true]
    exact case_5_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_6_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24get_5fzero
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_zero.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_zero.case_6
  store_step with CtorSpec.eo_bvand.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_zero.case_6
  store_step with ih.eo__24eo_5ftypeof s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24bv_5fbitwidth s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_v7 hinv2 s2 v7
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s3 0#u32 (0) (by rfl) hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping hinv3 s3
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_bin s4 e_v10 (by rw [he_v10]; rfl) h_v8 h_v9 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 he_v10 hinv4 e_v10 s4 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_zero.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 6 of `$get_zero`, called behind the test of its first pattern. -/
theorem try_6_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_6_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_zero.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_zero.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24get_5fzero
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_bvand as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.bvand) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__get_zero.case_6
  · simp only [ite_true]
    exact case_6_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__get_zero` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fzero.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_zero x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_zero.case_0 x_a0, EoCases.__get_zero.case_1 x_a0, EoCases.__get_zero.case_2 x_a0, EoCases.__get_zero.case_3 x_a0, EoCases.__get_zero.case_4 x_a0, EoCases.__get_zero.case_5 x_a0, EoCases.__get_zero.case_6 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_zero
  unfold EoCases.__get_zero.case_0 EoCases.__get_zero.case_1 EoCases.__get_zero.case_2 EoCases.__get_zero.case_3 EoCases.__get_zero.case_4 EoCases.__get_zero.case_5 EoCases.__get_zero.case_6
  logos_eq

theorem body_eo__24get_5fzero_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5fzero s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_zero x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fzero.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fzero
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24get_5fzero_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24get_5fzero_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with try_2_eo__24get_5fzero_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  case_step with try_3_eo__24get_5fzero_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2
  case_step with try_4_eo__24get_5fzero_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3
  case_step with try_5_eo__24get_5fzero_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3 hc4
  case_step with try_6_eo__24get_5fzero_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5
  body_stuck hinv7 hG using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5 hc6 in EoCases.__get_zero.case_0 EoCases.__get_zero.case_1 EoCases.__get_zero.case_2 EoCases.__get_zero.case_3 EoCases.__get_zero.case_4 EoCases.__get_zero.case_5 EoCases.__get_zero.case_6

theorem eo__24get_5fzero_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fzero.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5fzero
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5fzero s1 a0) (fun s' t => Represents.rep s' t (__get_zero x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fzero_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24greatest_5fint_5flt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24greatest_5fint_5flt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__greatest_int_lt.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__greatest_int_lt.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24greatest_5fint_5flt
  have hG := Store.Grows.refl s
  step as ⟨e_v0, he_v0⟩
  store_step with Store.builtin_spec_to_q s e_v0 (by rw [he_v0]; rfl) h_a0 hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping he_v0 e_v0
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_to_z s1 e_v1 (by rw [he_v1]; rfl) h_a0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping he_v1 hinv1 e_v1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_to_q s2 e_v2 (by rw [he_v2]; rfl) h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  step as ⟨e_v3, he_v3⟩
  store_step with Store.builtin_spec_eq s3 e_v3 (by rw [he_v3]; rfl) h_v0 h_v2 hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 dropping h_v0 h_v2 he_v3 hinv3 e_v3 s3 v0 v2
  have h_ite_v8 := (show if_0_eo__24greatest_5fint_5flt s4 v3 a0 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24greatest_5fint_5flt
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v3 with ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩ | ⟨hx_4, hbv_4⟩
    · ite_branch hbv_4
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by rfl) hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 dropping h_v3 v3
      step as ⟨e_v5, he_v5⟩
      store_step with Store.builtin_spec_to_z s5 e_v5 (by rw [he_v5]; rfl) h_a0 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_v4 dropping he_v5 e_v5
      step as ⟨e_v6, he_v6⟩
      store_step with Store.builtin_spec_add s6 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 dropping h_v4 h_v5 he_v6 hinv6 e_v6 s6 v4 v5
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_4 h_v6)
    · ite_branch hbv_4
      step as ⟨e_v7, he_v7⟩
      store_step with Store.builtin_spec_to_z s4 e_v7 (by rw [he_v7]; rfl) h_a0 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_a0 h_v3 he_v7 e_v7 v3
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_4 h_v7)
    · ite_branch hbv_4
      ite_stuck hinv4 hG with hx_4)
  store_step with h_ite_v8 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_a0 h_ite_v8 h_v3 hinv4 s4 v3
  case_done hinv5 hG with h_v8 in EoCases.__greatest_int_lt.case_0 using hn_a0

/-- logos's `__greatest_int_lt` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24greatest_5fint_5flt.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __greatest_int_lt x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__greatest_int_lt.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __greatest_int_lt
  unfold EoCases.__greatest_int_lt.case_0
  logos_eq

theorem body_eo__24greatest_5fint_5flt_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24greatest_5fint_5flt s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__greatest_int_lt x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24greatest_5fint_5flt.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24greatest_5fint_5flt
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24greatest_5fint_5flt_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__greatest_int_lt.case_0

theorem eo__24greatest_5fint_5flt_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24greatest_5fint_5flt.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24greatest_5fint_5flt
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24greatest_5fint_5flt s1 a0) (fun s' t => Represents.rep s' t (__greatest_int_lt x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24greatest_5fint_5flt_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24iota_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24iota_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__iota_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__iota_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24iota_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__iota_rec.case_0
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__iota_rec.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__iota_rec.case_0
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with CtorSpec.eo_Int.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v5 v6 _ _ hinv4 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv4 s4 v5 v6
  case_done hinv5 hG with h_v7 in EoCases.__iota_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

set_option linter.internalConstructors false in
/-- Case 0 of `$iota_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24iota_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24iota_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__iota_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__iota_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24iota_5frec
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo__40_40TypedList_2enil as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_nil) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__iota_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24iota_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24iota_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24iota_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__iota_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__iota_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24iota_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__iota_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__iota_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__iota_rec.case_1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s1 0#u32 (0) (by rfl) hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__iota_rec.case_1
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 a1 _ _ hinv3 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v8 hinv3 s3 v8
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 h_v9 dropping hinv4 s4
  step as ⟨e_v11, he_v11⟩
  store_step with Store.builtin_spec_add s5 e_v11 (by rw [he_v11]; rfl) h_a1 h_v10 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_a1 h_v10 he_v11 hinv5 e_v11 s5 v10
  store_step with ih.eo__24iota_5frec s6 v2 v11 _ _ hinv6 h64 (hG.rem hrem) h_v2 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with Store.apply_mk_rep s7 v9 v12 _ _ hinv7 h64 h_v9 h_v12 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v9 hinv7 s7 v12 v9
  case_done hinv8 hG with h_v13 in EoCases.__iota_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$iota_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24iota_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24iota_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__iota_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__iota_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24iota_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40TypedList_2econs as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_TypedList_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__iota_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24iota_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__iota_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24iota_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __iota_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__iota_rec.case_0 x_a0 x_a1, EoCases.__iota_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __iota_rec
  unfold EoCases.__iota_rec.case_0 EoCases.__iota_rec.case_1
  logos_eq

theorem body_eo__24iota_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24iota_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__iota_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24iota_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24iota_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24iota_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24iota_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__iota_rec.case_0 EoCases.__iota_rec.case_1

theorem eo__24iota_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24iota_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24iota_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 925#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24iota_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__iota_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_925 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_925 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24iota_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fabsorb_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fabsorb s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_absorb.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_absorb.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fabsorb
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_absorb.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_absorb.case_0
  store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v4 dropping h_v2 h_v6 hinv1 s1 v2 v6
  store_step with ih.eo__24is_5fabsorb_5frec s2 v4 v7 a1 _ _ _ hinv2 h64 (hG.rem hrem) h_v4 h_v7 h_a1 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a1 h_v4 h_v7 hinv2 s2 v4 v7
  case_done hinv3 hG with h_v8 in EoCases.__is_absorb.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__is_absorb` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fabsorb.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __is_absorb x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_absorb.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __is_absorb
  unfold EoCases.__is_absorb.case_0
  logos_eq

theorem body_eo__24is_5fabsorb_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24is_5fabsorb s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_absorb x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fabsorb.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24is_5fabsorb
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24is_5fabsorb_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__is_absorb.case_0

theorem eo__24is_5fabsorb_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fabsorb.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24is_5fabsorb
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24is_5fabsorb s1 a0 a1) (fun s' t => Represents.rep s' t (__is_absorb x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fabsorb_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fabsorb_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fabsorb_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_absorb_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_absorb_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fabsorb_5frec
  have hG := Store.Grows.refl s
  pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__is_absorb_rec.case_0
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a1 h_a2
  case_done hinv1 hG with h_v0 in EoCases.__is_absorb_rec.case_0 using hn_a0 hn_a1 hn_a2

theorem case_1_eo__24is_5fabsorb_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fabsorb_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_absorb_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_absorb_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fabsorb_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_absorb_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_absorb_rec.case_1
  pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__is_absorb_rec.case_1
  store_step with ih.eo__24is_5fabsorb_5frec s a0 v5 a2 _ _ _ hinv h64 hrem h_a0 h_v5 h_a2 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_a1 h_v1 h_v4 h_v5 v1 v4 v5
  have h_ite_v9 := (show if_0_eo__24is_5fabsorb_5frec s1 v6 a0 v2 a2 ⦃ r s' => s'.Inv ∧ s1.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24is_5fabsorb_5frec
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s1
    rcases Store.boolean_value_term h_v6 with ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩ | ⟨hx_7, hbv_7⟩
    · ite_branch hbv_7
      store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 dropping h_v6 v6
      ite_done hinv2 hG with (eo_ite_true_rep _ hx_7 h_v7)
    · ite_branch hbv_7
      store_step with ih.eo__24is_5fabsorb_5frec s1 a0 v2 a2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v2 h_a2 as ⟨v8, s2, hinv2, h_v8⟩ growing hG carrying dropping h_a0 h_a2 h_v2 h_v6 v2 v6
      ite_done hinv2 hG with (eo_ite_false_rep _ hx_7 h_v8)
    · ite_branch hbv_7
      ite_stuck hinv1 hG with hx_7)
  store_step with h_ite_v9 as ⟨v9, s2, hinv2, h_v9⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v9 h_v2 h_v6 hinv1 s1 v2 v6
  case_done hinv2 hG with h_v9 in EoCases.__is_absorb_rec.case_1 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24is_5fabsorb_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24is_5fabsorb_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_absorb_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_absorb_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24is_5fabsorb_5frec
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__is_absorb_rec.case_2 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__is_absorb_rec`, each the program's cases from its first on. -/
theorem eo__24is_5fabsorb_5frec.helper_2 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___is_absorb_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__is_absorb_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_2___is_absorb_rec
  unfold EoCases.__is_absorb_rec.case_2
  logos_eq_deep

theorem eo__24is_5fabsorb_5frec.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___is_absorb_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__is_absorb_rec.case_1 x_a0 x_a1 x_a2, EoCases.__is_absorb_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24is_5fabsorb_5frec.helper_2
  conv => lhs; unfold Eo.__eo_l_1___is_absorb_rec
  unfold EoCases.__is_absorb_rec.case_1
  logos_eq_deep

/-- logos's `__is_absorb_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fabsorb_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __is_absorb_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_absorb_rec.case_0 x_a0 x_a1 x_a2, EoCases.__is_absorb_rec.case_1 x_a0 x_a1 x_a2, EoCases.__is_absorb_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __is_absorb_rec
  unfold EoCases.__is_absorb_rec.case_0
  have hn := eo__24is_5fabsorb_5frec.helper_1
  logos_eq_deep

theorem body_eo__24is_5fabsorb_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24is_5fabsorb_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_absorb_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fabsorb_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24is_5fabsorb_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24is_5fabsorb_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24is_5fabsorb_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24is_5fabsorb_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__is_absorb_rec.case_0 EoCases.__is_absorb_rec.case_1 EoCases.__is_absorb_rec.case_2

theorem eo__24is_5fabsorb_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fabsorb_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24is_5fabsorb_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 927#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24is_5fabsorb_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__is_absorb_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_927 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_927 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fabsorb_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5farith_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5farith_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_arith_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_arith_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5farith_5ftype
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__is_arith_type.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__is_arith_type.case_0 using hn_a0

/-- Case 0 of `$is_arith_type`, called behind the test of its first pattern. -/
theorem try_0_eo__24is_5farith_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24is_5farith_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_arith_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_arith_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24is_5farith_5ftype
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_Int as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.Int) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_arith_type.case_0
  · simp only [ite_true]
    exact case_0_eo__24is_5farith_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24is_5farith_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5farith_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_arith_type.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_arith_type.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5farith_5ftype
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Real.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__is_arith_type.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__is_arith_type.case_1 using hn_a0

/-- Case 1 of `$is_arith_type`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5farith_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5farith_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_arith_type.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_arith_type.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5farith_5ftype
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_Real as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.Real) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_arith_type.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5farith_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__is_arith_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5farith_5ftype.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __is_arith_type x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_arith_type.case_0 x_a0, EoCases.__is_arith_type.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __is_arith_type
  unfold EoCases.__is_arith_type.case_0 EoCases.__is_arith_type.case_1
  logos_eq

theorem body_eo__24is_5farith_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24is_5farith_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_arith_type x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5farith_5ftype.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24is_5farith_5ftype
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24is_5farith_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24is_5farith_5ftype_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__is_arith_type.case_0 EoCases.__is_arith_type.case_1

theorem eo__24is_5farith_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5farith_5ftype.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24is_5farith_5ftype
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24is_5farith_5ftype s1 a0) (fun s' t => Represents.rep s' t (__is_arith_type x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5farith_5ftype_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_0 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_closed_rec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_closed_rec.case_0
  pat_unapply h_v5 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__is_closed_rec.case_0
  pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__is_closed_rec.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_a1 h_v2 h_v4 h_v8 h_v10 h_v11 dropping h_a0 h_v1 h_v5 h_v7 v1 v5 v7
  pat_same v10 v12 with h_v10 h_v12 using hinv1 else hinv1 hG in EoCases.__is_closed_rec.case_0
  store_step with ih.eo__24is_5fclosed_5frec s1 v4 a1 _ _ hinv1 h64 (hG.rem hrem) h_v4 h_a1 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_v2 h_v8 h_v11 dropping h_v10 h_v12 h_v4 hinv1 s1 v10 v12 v4
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a1 h_v2 h_v8 h_v11 h_v13 dropping hinv2 s2
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a1 h_v2 h_v8 h_v11 h_v13 h_v14 dropping hinv3 s3
  store_step with Store.apply_rep s4 v15 v11 _ _ hinv4 h64 h_v15 h_v11 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a1 h_v2 h_v8 h_v13 h_v14 dropping h_v11 h_v15 hinv4 s4 v11 v15
  store_step with Store.apply_rep s5 v16 v8 _ _ hinv5 h64 h_v16 h_v8 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a1 h_v2 h_v13 h_v14 dropping h_v16 h_v8 hinv5 s5 v16 v8
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s6 e_v18 (by rw [he_v18]; rfl) h_v14 h_v17 h_a1 hinv6 h64 (hG.rem hrem) (by not_left_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v13 dropping h_a1 h_v14 h_v17 he_v18 hinv6 e_v18 s6 v14 v17
  store_step with ih.eo__24is_5fclosed_5frec s7 v2 v18 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_v18 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v13 dropping h_v18 h_v2 hinv7 s7 v18 v2
  step as ⟨e_v20, he_v20⟩
  store_step with Store.builtin_spec_and s8 e_v20 (by rw [he_v20]; rfl) h_v13 h_v19 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying dropping h_v13 h_v19 he_v20 hinv8 e_v20 s8 v13 v19
  case_done hinv9 hG with h_v20 in EoCases.__is_closed_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

theorem case_1_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_1 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_closed_rec.case_1
  store_step with ih.eo__24is_5fclosed_5frec s v1 a1 _ _ hinv h64 hrem h_v1 h_a1 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 v1
  store_step with ih.eo__24is_5fclosed_5frec s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v3 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_and s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  case_done hinv3 hG with h_v5 in EoCases.__is_closed_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2

theorem case_2_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_2 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__24emb_5fVar.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__is_closed_rec.case_2
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__24emb_5fVar.fields_ne_stuck hinv h_a0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  step as ⟨e_v4, he_v4⟩
  store_step with CtorSpec.eo__24emb_5fVar.construct s1 e_v4 (by rw [he_v4]; rfl) h_v1 h_v2 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v3 dropping h_v1 h_v2 he_v4 hinv1 e_v4 s1 v1 v2
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v5 (by rw [he_v5]; rfl) h_v3 h_a1 h_v4 hinv2 h64 (hG.rem hrem) (by not_left_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_a1 h_v3 h_v4 he_v5 hinv2 e_v5 s2 v3 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_is_neg s3 e_v6 (by rw [he_v6]; rfl) h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_not s4 e_v7 (by rw [he_v7]; rfl) h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v6 he_v7 hinv4 e_v7 s4 v6
  case_done hinv5 hG with h_v7 in EoCases.__is_closed_rec.case_2 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 2 of `$is_closed_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_2 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_2_eo__24is_5fclosed_5frec s a0 a1 = case_2_eo__24is_5fclosed_5frec s a0 a1 from by
    unfold try_2_eo__24is_5fclosed_5frec case_2_eo__24is_5fclosed_5frec
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_2_eo__24is_5fclosed_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_3 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40quantifiers_5fskolemize.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ else hinv hG in EoCases.__is_closed_rec.case_3
  obtain ⟨hn_v1, hn_v2⟩ := CtorSpec.eo__40quantifiers_5fskolemize.fields_ne_stuck hinv h_a0
  case_again hinv hG with h_v1 h_a1 in EoCases.__is_closed_rec.case_3 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 3 of `$is_closed_rec`, called behind the test of its first pattern. -/
theorem try_3_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_3_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_3 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_3_eo__24is_5fclosed_5frec s a0 a1 = case_3_eo__24is_5fclosed_5frec s a0 a1 from by
    unfold try_3_eo__24is_5fclosed_5frec case_3_eo__24is_5fclosed_5frec
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_3_eo__24is_5fclosed_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_4_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_4 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  pat_destruct CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.destruct h_a0 as ⟨v1, x_v1, h_v1⟩ ⟨v2, x_v2, h_v2⟩ ⟨v3, x_v3, h_v3⟩ else hinv hG in EoCases.__is_closed_rec.case_4
  obtain ⟨hn_v1, hn_v2, hn_v3⟩ := CtorSpec.eo__40re_5funfold_5fpos_5fcomponent.fields_ne_stuck hinv h_a0
  store_step with ih.eo__24is_5fclosed_5frec s v1 a1 _ _ hinv h64 hrem h_v1 h_a1 as ⟨v4, s1, hinv1, h_v4⟩ growing hG carrying h_a1 h_v2 dropping h_a0 h_v1 h_v3 v1 v3
  store_step with ih.eo__24is_5fclosed_5frec s1 v2 a1 _ _ hinv1 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v5, s2, hinv2, h_v5⟩ growing hG carrying h_v4 dropping h_a1 h_v2 hinv1 s1 v2
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_and s2 e_v6 (by rw [he_v6]; rfl) h_v4 h_v5 hinv2 h64 as ⟨v6, s3, hinv3, h_v6⟩ growing hG carrying dropping h_v4 h_v5 he_v6 hinv2 e_v6 s2 v4 v5
  case_done hinv3 hG with h_v6 in EoCases.__is_closed_rec.case_4 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v3

/-- Case 4 of `$is_closed_rec`, called behind the test of its first pattern. -/
theorem try_4_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_4_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_4 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  rw [show try_4_eo__24is_5fclosed_5frec s a0 a1 = case_4_eo__24is_5fclosed_5frec s a0 a1 from by
    unfold try_4_eo__24is_5fclosed_5frec case_4_eo__24is_5fclosed_5frec
    exact Store.guard_destruct _ _ _ _ rfl]
  exact case_4_eo__24is_5fclosed_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_5_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_5_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_closed_rec.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__is_closed_rec.case_5 x_a0 x_a1 = some (__is_closed_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__is_closed_rec.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__is_closed_rec.case_5 using hn_a0 hn_a1

/-- logos's `__is_closed_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fclosed_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __is_closed_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_closed_rec.case_0 x_a0 x_a1, EoCases.__is_closed_rec.case_1 x_a0 x_a1, EoCases.__is_closed_rec.case_2 x_a0 x_a1, EoCases.__is_closed_rec.case_3 x_a0 x_a1, EoCases.__is_closed_rec.case_4 x_a0 x_a1, EoCases.__is_closed_rec.case_5 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __is_closed_rec
  unfold EoCases.__is_closed_rec.case_0 EoCases.__is_closed_rec.case_1 EoCases.__is_closed_rec.case_2 EoCases.__is_closed_rec.case_3 EoCases.__is_closed_rec.case_4 EoCases.__is_closed_rec.case_5
  logos_eq

theorem step_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__is_closed_rec x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __is_closed_rec x_a0 x_a1 = __is_closed_rec y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fclosed_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24is_5fclosed_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24is_5fclosed_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24is_5fclosed_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_step with try_2_eo__24is_5fclosed_5frec_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1
  round_step with try_3_eo__24is_5fclosed_5frec_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc3⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1 hc2
  round_step with try_4_eo__24is_5fclosed_5frec_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc4⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1 hc2 hc3
  round_step with case_5_eo__24is_5fclosed_5frec_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s7, hinv7, hc5⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4
  round_stuck hinv7 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4 hc5 in EoCases.__is_closed_rec.case_0 EoCases.__is_closed_rec.case_1 EoCases.__is_closed_rec.case_2 EoCases.__is_closed_rec.case_3 EoCases.__is_closed_rec.case_4 EoCases.__is_closed_rec.case_5

theorem body_eo__24is_5fclosed_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_closed_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24is_5fclosed_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_closed_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24is_5fclosed_5frec body_eo__24is_5fclosed_5frec_loop
  step with step_eo__24is_5fclosed_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, u1, y1, hnext, hrep0, hrep1, heq⟩ := hr
      simp only
      have hlen : next.length = 2 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      step as ⟨b1, hb1⟩
      obtain rfl : b1 = u1 := by simp [hb1, hnext]
      have hrec := ihl s1.budget (by omega) b0 b1 s1 y0 y1 le_rfl hinv1 (hg1.rem hrem)  hrep0  hrep1
      unfold body_eo__24is_5fclosed_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24is_5fclosed_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fclosed_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24is_5fclosed_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 929#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24is_5fclosed_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__is_closed_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_929 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_929 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fclosed_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fcons_5fapp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fcons_5fapp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_cons_app.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__is_cons_app.case_0 x_a0 = some (__is_cons_app y0)
      | core.result.Result.Ok none => EoCases.__is_cons_app.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fcons_5fapp
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_cons_app.case_0
  case_again hinv hG with h_v1 in EoCases.__is_cons_app.case_0 using hn_a0 hn_v1 hn_v2

theorem case_1_eo__24is_5fcons_5fapp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fcons_5fapp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__is_cons_app.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__is_cons_app.case_1 x_a0 = some (__is_cons_app y0)
      | core.result.Result.Ok none => EoCases.__is_cons_app.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fcons_5fapp
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_tuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_is_eq s1 e_v1 (by rw [he_v1]; rfl) h_a0 h_v0 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 dropping h_v0 he_v1 hinv1 e_v1 s1 v0
  have h_ite_v9 := (show if_1_eo__24is_5fcons_5fapp s2 v1 a0 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24is_5fcons_5fapp
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v1 with ⟨hx_2, hbv_2⟩ | ⟨hx_2, hbv_2⟩ | ⟨hx_2, hbv_2⟩
    · ite_branch hbv_2
      store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 dropping h_v1 v1
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_2 h_v2)
    · ite_branch hbv_2
      store_step with CtorSpec.eo_tuple_2eunit.constant s2 hinv2 h64 as ⟨v3, s3, hinv3, h_v3⟩ growing hG carrying h_a0 dropping h_v1 v1
      step as ⟨e_v4, he_v4⟩
      store_step with Store.builtin_spec_is_eq s3 e_v4 (by rw [he_v4]; rfl) h_a0 h_v3 hinv3 h64 as ⟨v4, s4, hinv4, h_v4⟩ growing hG carrying h_a0 dropping h_v3 he_v4 e_v4 v3
      have h_ite_v8 := (show if_0_eo__24is_5fcons_5fapp s4 v4 a0 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24is_5fcons_5fapp
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v4 with ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩ | ⟨hx_5, hbv_5⟩
        · ite_branch hbv_5
          store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v5, s5, hinv5, h_v5⟩ growing hG carrying h_a0 dropping h_v4 v4
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_5 h_v5)
        · ite_branch hbv_5
          store_step with ih.eo__24eo_5fdt_5fselectors s4 a0 _ hinv4 h64 (hG.rem hrem) h_a0 as ⟨v6, s5, hinv5, h_v6⟩ growing hG carrying dropping h_a0 h_v4 v4
          step as ⟨e_v7, he_v7⟩
          store_step with Store.builtin_spec_is_ok s5 e_v7 (by rw [he_v7]; rfl) h_v6 hinv5 h64 as ⟨v7, s6, hinv6, h_v7⟩ growing hG carrying dropping h_v6 he_v7 e_v7 v6
          ite_done hinv6 hG with (eo_ite_false_rep _ hx_5 h_v7)
        · ite_branch hbv_5
          ite_stuck hinv4 hG with hx_5)
      store_step with h_ite_v8 as ⟨v8, s5, hinv5, h_v8⟩ growing hG carrying dropping h_a0 h_ite_v8 h_v4 hinv4 s4 v4
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_2 h_v8)
    · ite_branch hbv_2
      ite_stuck hinv2 hG with hx_2)
  store_step with h_ite_v9 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying dropping h_a0 h_ite_v9 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v9 in EoCases.__is_cons_app.case_1 using hn_a0

/-- logos's `__is_cons_app` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fcons_5fapp.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __is_cons_app x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_cons_app.case_0 x_a0, EoCases.__is_cons_app.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __is_cons_app
  unfold EoCases.__is_cons_app.case_0 EoCases.__is_cons_app.case_1
  logos_eq

theorem step_eo__24is_5fcons_5fapp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24is_5fcons_5fapp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__is_cons_app x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __is_cons_app x_a0 = __is_cons_app y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fcons_5fapp.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24is_5fcons_5fapp
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  round_step with case_0_eo__24is_5fcons_5fapp_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 hbud using hn_a0
  round_step with case_1_eo__24is_5fcons_5fapp_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 hbud using hn_a0 hc0
  round_stuck hinv3 hG using hn_a0 hc0 hc1 in EoCases.__is_cons_app.case_0 EoCases.__is_cons_app.case_1

theorem body_eo__24is_5fcons_5fapp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24is_5fcons_5fapp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_cons_app x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24is_5fcons_5fapp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_cons_app x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24is_5fcons_5fapp body_eo__24is_5fcons_5fapp_loop
  step with step_eo__24is_5fcons_5fapp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
  cases r with
  | Err e => simp only [WP.dspec_ok, WP.uncurry'_pair]; exact ⟨hinv1, hg1, trivial⟩
  | Ok nx =>
    cases nx with
    | Done value =>
      simp only [WP.dspec_ok, WP.uncurry'_pair]
      exact ⟨hinv1, hg1, hr⟩
    | Again next =>
      obtain ⟨hlt, u0, y0, hnext, hrep0, heq⟩ := hr
      simp only
      have hlen : next.length = 1 := by simp [Array.length, hnext]
      step as ⟨b0, hb0⟩
      obtain rfl : b0 = u0 := by simp [hb0, hnext]
      have hrec := ihl s1.budget (by omega) b0 s1 y0 le_rfl hinv1 (hg1.rem hrem)  hrep0
      unfold body_eo__24is_5fcons_5fapp at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24is_5fcons_5fapp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fcons_5fapp.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24is_5fcons_5fapp
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 930#u32 _ [a0] rfl
    (fun s1 => body_eo__24is_5fcons_5fapp s1 a0) (fun s' t => Represents.rep s' t (__is_cons_app x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_930 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_930 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fcons_5fapp_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5feq_5fmaybe_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5feq_5fmaybe_5fto_5freal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_eq_maybe_to_real.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_eq_maybe_to_real.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5feq_5fmaybe_5fto_5freal
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__is_eq_maybe_to_real.case_0
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  case_done hinv1 hG with h_v0 in EoCases.__is_eq_maybe_to_real.case_0 using hn_a0 hn_a1

theorem case_1_eo__24is_5feq_5fmaybe_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5feq_5fmaybe_5fto_5freal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5feq_5fmaybe_5fto_5freal
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_eq_maybe_to_real.case_1
  store_step with CtorSpec.eo_to_5freal.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__is_eq_maybe_to_real.case_1
  pat_same a1 v2 with h_a1 h_v2 using hinv1 else hinv1 hG in EoCases.__is_eq_maybe_to_real.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_a1 h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  case_done hinv2 hG with h_v4 in EoCases.__is_eq_maybe_to_real.case_1 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 1 of `$is_eq_maybe_to_real`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5feq_5fmaybe_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5feq_5fmaybe_5fto_5freal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5feq_5fmaybe_5fto_5freal
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_to_5freal as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.to_real) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_eq_maybe_to_real.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5feq_5fmaybe_5fto_5freal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's fall-through helpers of `__is_eq_maybe_to_real`, each the program's cases from its first on. -/
theorem eo__24is_5feq_5fmaybe_5fto_5freal.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___is_eq_maybe_to_real x_a0 x_a1 =
      firstSome [EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___is_eq_maybe_to_real
  unfold EoCases.__is_eq_maybe_to_real.case_1
  logos_eq_deep

/-- logos's `__is_eq_maybe_to_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5feq_5fmaybe_5fto_5freal.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __is_eq_maybe_to_real x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_eq_maybe_to_real.case_0 x_a0 x_a1, EoCases.__is_eq_maybe_to_real.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __is_eq_maybe_to_real
  unfold EoCases.__is_eq_maybe_to_real.case_0
  have hn := eo__24is_5feq_5fmaybe_5fto_5freal.helper_1
  logos_eq_deep

theorem body_eo__24is_5feq_5fmaybe_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24is_5feq_5fmaybe_5fto_5freal s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_eq_maybe_to_real x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5feq_5fmaybe_5fto_5freal.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24is_5feq_5fmaybe_5fto_5freal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24is_5feq_5fmaybe_5fto_5freal_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24is_5feq_5fmaybe_5fto_5freal_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__is_eq_maybe_to_real.case_0 EoCases.__is_eq_maybe_to_real.case_1

theorem eo__24is_5feq_5fmaybe_5fto_5freal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5feq_5fmaybe_5fto_5freal.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24is_5feq_5fmaybe_5fto_5freal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24is_5feq_5fmaybe_5fto_5freal s1 a0 a1) (fun s' t => Represents.rep s' t (__is_eq_maybe_to_real x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5feq_5fmaybe_5fto_5freal_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5finstantiation_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5finstantiation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_instantiation.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_instantiation.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5finstantiation
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__is_instantiation.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__is_instantiation.case_0
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__is_instantiation.case_0 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 0 of `$is_instantiation`, called behind the test of its first pattern. -/
theorem try_0_eo__24is_5finstantiation_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24is_5finstantiation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_instantiation.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_instantiation.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24is_5finstantiation
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_instantiation.case_0
  · simp only [ite_true]
    exact case_0_eo__24is_5finstantiation_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24is_5finstantiation_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5finstantiation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_instantiation.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_instantiation.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5finstantiation
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_instantiation.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_instantiation.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_instantiation.case_1
  pat_destruct CtorSpec.eo__24emb_5fVar.destruct h_v5 as ⟨v8, x_v8, h_v8⟩ ⟨v9, x_v9, h_v9⟩ else hinv1 hG in EoCases.__is_instantiation.case_1
  obtain ⟨hn_v8, hn_v9⟩ := CtorSpec.eo__24emb_5fVar.fields_ne_stuck hinv1 h_v5
  pat_unapply h_a1 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__is_instantiation.case_1
  pat_unapply h_v11 as ⟨v14, v15, x_v14, x_v15, h_v14, h_v15, hn_v14, hn_v15⟩ using hinv1 else hinv1 hG in EoCases.__is_instantiation.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v16, s2, hinv2, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 h_v15 dropping h_a1 h_v11 h_v4 h_v5 h_v6 h_v8 hinv1 s1 v11 v4 v5 v6 v8
  pat_same v14 v16 with h_v14 h_v16 using hinv2 else hinv2 hG in EoCases.__is_instantiation.case_1
  store_step with ih.eo__24eo_5ftypeof s2 v15 _ hinv2 h64 (hG.rem hrem) h_v15 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v14 h_v15 h_v16 hinv2 s2 v14 v15 v16
  have h_req_v19 := (show requires_0_eo__24is_5finstantiation s3 v17 v9 v2 v12 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24is_5finstantiation
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v17 v9 with h_v17 h_v9 using hinv3 hG
    req_stuck h_v17 as hq_v17 using hinv3 hG
    store_step with ih.eo__24is_5finstantiation s3 v2 v12 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_v12 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying dropping h_v12 h_v17 h_v2 h_v9 hinv3 s3 v12 v17 v2 v9
    req_done hinv4 hG with h_v18 using hq_v17)
  store_step with h_req_v19 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying dropping h_req_v19 h_v12 h_v17 h_v2 h_v9 hinv3 s3 v12 v17 v2 v9
  case_done hinv5 hG with h_v19 in EoCases.__is_instantiation.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v14 hn_v15

set_option linter.internalConstructors false in
/-- Case 1 of `$is_instantiation`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5finstantiation_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5finstantiation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_instantiation.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_instantiation.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5finstantiation
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_instantiation.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5finstantiation_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__is_instantiation` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5finstantiation.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __is_instantiation x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_instantiation.case_0 x_a0 x_a1, EoCases.__is_instantiation.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __is_instantiation
  unfold EoCases.__is_instantiation.case_0 EoCases.__is_instantiation.case_1
  logos_eq

theorem body_eo__24is_5finstantiation_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24is_5finstantiation s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_instantiation x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5finstantiation.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24is_5finstantiation
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24is_5finstantiation_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24is_5finstantiation_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__is_instantiation.case_0 EoCases.__is_instantiation.case_1

theorem eo__24is_5finstantiation_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5finstantiation.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24is_5finstantiation
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 932#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24is_5finstantiation s1 a0 a1) (fun s' t => Represents.rep s' t (__is_instantiation x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_932 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_932 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5finstantiation_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts.case_0
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_to_q s e_v6 (by rw [he_v6]; rfl) h_v5 hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 he_v6 e_v6 v1
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s1 _ hinv1 h64 as ⟨v8, s2, hinv2, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 h_v6 dropping hinv1 s1
  replace h_v8 := Represents.rep_of_eq h_v8 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_eq s2 e_v9 (by rw [he_v9]; rfl) h_v6 h_v8 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 h_v8 he_v9 hinv2 e_v9 s2 v6 v8
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_to_q s3 e_v10 (by rw [he_v10]; rfl) h_v2 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 h_v4 h_v5 h_v9 dropping he_v10 hinv3 e_v10 s3
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
  try rw [ite_eq_right (by simp)]
  store_step with Store.literal_rational_spec s4 _ hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 h_v4 h_v5 h_v9 h_v10 dropping hinv4 s4
  replace h_v12 := Represents.rep_of_eq h_v12 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_eq s5 e_v13 (by rw [he_v13]; rfl) h_v10 h_v12 hinv5 h64 as ⟨v13, s6, hinv6, h_v13⟩ growing hG carrying h_v2 h_v4 h_v5 h_v9 dropping h_v10 h_v12 he_v13 hinv5 e_v13 s5 v10 v12
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_or s6 e_v14 (by rw [he_v14]; rfl) h_v9 h_v13 hinv6 h64 as ⟨v14, s7, hinv7, h_v14⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v13 h_v9 he_v14 hinv6 e_v14 s6 v13 v9
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_not s7 e_v15 (by rw [he_v15]; rfl) h_v14 hinv7 h64 as ⟨v15, s8, hinv8, h_v15⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v14 he_v15 hinv7 e_v15 s7 v14
  store_step with Store.apply_rep s8 v4 v5 _ _ hinv8 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s9, hinv9, h_v16⟩ growing hG carrying h_v2 h_v15 dropping h_v4 h_v5 hinv8 s8 v4 v5
  store_step with Store.apply_rep s9 v16 v2 _ _ hinv9 h64 h_v16 h_v2 (by ns_tac) (by ns_tac) as ⟨v17, s10, hinv10, h_v17⟩ growing hG carrying h_v15 dropping h_v16 h_v2 hinv9 s9 v16 v2
  store_step with ih.eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s10 v17 _ hinv10 h64 (hG.rem hrem) h_v17 as ⟨v18, s11, hinv11, h_v18⟩ growing hG carrying h_v15 dropping h_v17 hinv10 s10 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_and s11 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv11 h64 as ⟨v19, s12, hinv12, h_v19⟩ growing hG carrying dropping h_v15 h_v18 he_v19 hinv11 e_v19 s11 v15 v18
  case_done hinv12 hG with h_v19 in EoCases.__is_poly_norm_rel_consts.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__is_poly_norm_rel_consts` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fpoly_5fnorm_5frel_5fconsts.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __is_poly_norm_rel_consts x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_poly_norm_rel_consts.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __is_poly_norm_rel_consts
  unfold EoCases.__is_poly_norm_rel_consts.case_0
  logos_eq

theorem body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24is_5fpoly_5fnorm_5frel_5fconsts s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_poly_norm_rel_consts x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fpoly_5fnorm_5frel_5fconsts.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24is_5fpoly_5fnorm_5frel_5fconsts
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__is_poly_norm_rel_consts.case_0

theorem eo__24is_5fpoly_5fnorm_5frel_5fconsts_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fpoly_5fnorm_5frel_5fconsts.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24is_5fpoly_5fnorm_5frel_5fconsts
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24is_5fpoly_5fnorm_5frel_5fconsts s1 a0) (fun s' t => Represents.rep s' t (__is_poly_norm_rel_consts x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_0
  store_step with CtorSpec.eo__3c.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_poly_norm_rel_consts_rel.case_0
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_neg s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v14 := (show if_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s2 v7 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_neg s2 e_v9 (by rw [he_v9]; rfl) h_v5 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v9 e_v9 v5 v7
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_is_neg s3 e_v10 (by rw [he_v10]; rfl) h_v9 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 e_v10 v9
      have h_ite_v13 := (show if_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v10 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_11 h_v11)
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_11 h_v12)
        · ite_branch hbv_11
          ite_stuck hinv4 hG with hx_11)
      store_step with h_ite_v13 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 dropping h_ite_v13 h_v10 v10
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_8 h_v13)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v14 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 dropping h_ite_v14 h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v2 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v14 dropping he_v15 hinv3 e_v15 s3
  have h_ite_v22 := (show if_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v15 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v14 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_neg s4 e_v17 (by rw [he_v17]; rfl) h_v2 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v14 dropping h_v15 h_v2 he_v17 e_v17 v15 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_is_neg s5 e_v18 (by rw [he_v18]; rfl) h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_v14 dropping h_v17 he_v18 e_v18 v17
      have h_ite_v21 := (show if_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s6 v18 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_19 h_v19)
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_false_rep _ hx_19 h_v20)
        · ite_branch hbv_19
          ite_stuck hinv6 hG with hx_19)
      store_step with h_ite_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v14 dropping h_ite_v21 h_v18 v18
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_16 h_v21)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v22 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v14 dropping h_ite_v22 h_v15 h_v2 hinv4 s4 v15 v2
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_eq s5 e_v23 (by rw [he_v23]; rfl) h_v14 h_v22 hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v14 h_v22 he_v23 hinv5 e_v23 s5 v14 v22
  case_done hinv6 hG with h_v23 in EoCases.__is_poly_norm_rel_consts_rel.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 0 of `$is_poly_norm_rel_consts_rel`, called behind the test of its first pattern. -/
theorem try_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.lt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_0
  · simp only [ite_true]
    exact case_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_1
  store_step with CtorSpec.eo__3c_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_poly_norm_rel_consts_rel.case_1
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_neg s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v14 := (show if_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s2 v7 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_neg s2 e_v9 (by rw [he_v9]; rfl) h_v5 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v9 e_v9 v5 v7
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_is_neg s3 e_v10 (by rw [he_v10]; rfl) h_v9 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 e_v10 v9
      have h_ite_v13 := (show if_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v10 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_11 h_v11)
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_11 h_v12)
        · ite_branch hbv_11
          ite_stuck hinv4 hG with hx_11)
      store_step with h_ite_v13 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 dropping h_ite_v13 h_v10 v10
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_8 h_v13)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v14 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 dropping h_ite_v14 h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v2 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v14 dropping he_v15 hinv3 e_v15 s3
  have h_ite_v22 := (show if_7_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v15 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_7_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v14 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_neg s4 e_v17 (by rw [he_v17]; rfl) h_v2 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v14 dropping h_v15 h_v2 he_v17 e_v17 v15 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_is_neg s5 e_v18 (by rw [he_v18]; rfl) h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_v14 dropping h_v17 he_v18 e_v18 v17
      have h_ite_v21 := (show if_6_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s6 v18 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_6_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_19 h_v19)
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_false_rep _ hx_19 h_v20)
        · ite_branch hbv_19
          ite_stuck hinv6 hG with hx_19)
      store_step with h_ite_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v14 dropping h_ite_v21 h_v18 v18
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_16 h_v21)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v22 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v14 dropping h_ite_v22 h_v15 h_v2 hinv4 s4 v15 v2
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_eq s5 e_v23 (by rw [he_v23]; rfl) h_v14 h_v22 hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v14 h_v22 he_v23 hinv5 e_v23 s5 v14 v22
  case_done hinv6 hG with h_v23 in EoCases.__is_poly_norm_rel_consts_rel.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$is_poly_norm_rel_consts_rel`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3c_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.leq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_2
  store_step with CtorSpec.eo__3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_poly_norm_rel_consts_rel.case_2
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__is_poly_norm_rel_consts_rel.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 2 of `$is_poly_norm_rel_consts_rel`, called behind the test of its first pattern. -/
theorem try_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.eq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_2
  · simp only [ite_true]
    exact case_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_3
  store_step with CtorSpec.eo__3e_3d.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_poly_norm_rel_consts_rel.case_3
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_neg s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v14 := (show if_9_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s2 v7 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_9_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_neg s2 e_v9 (by rw [he_v9]; rfl) h_v5 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v9 e_v9 v5 v7
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_is_neg s3 e_v10 (by rw [he_v10]; rfl) h_v9 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 e_v10 v9
      have h_ite_v13 := (show if_8_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v10 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_8_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_11 h_v11)
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_11 h_v12)
        · ite_branch hbv_11
          ite_stuck hinv4 hG with hx_11)
      store_step with h_ite_v13 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 dropping h_ite_v13 h_v10 v10
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_8 h_v13)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v14 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 dropping h_ite_v14 h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v2 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v14 dropping he_v15 hinv3 e_v15 s3
  have h_ite_v22 := (show if_11_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v15 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_11_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v14 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_neg s4 e_v17 (by rw [he_v17]; rfl) h_v2 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v14 dropping h_v15 h_v2 he_v17 e_v17 v15 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_is_neg s5 e_v18 (by rw [he_v18]; rfl) h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_v14 dropping h_v17 he_v18 e_v18 v17
      have h_ite_v21 := (show if_10_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s6 v18 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_10_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_19 h_v19)
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_false_rep _ hx_19 h_v20)
        · ite_branch hbv_19
          ite_stuck hinv6 hG with hx_19)
      store_step with h_ite_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v14 dropping h_ite_v21 h_v18 v18
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_16 h_v21)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v22 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v14 dropping h_ite_v22 h_v15 h_v2 hinv4 s4 v15 v2
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_eq s5 e_v23 (by rw [he_v23]; rfl) h_v14 h_v22 hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v14 h_v22 he_v23 hinv5 e_v23 s5 v14 v22
  case_done hinv6 hG with h_v23 in EoCases.__is_poly_norm_rel_consts_rel.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 3 of `$is_poly_norm_rel_consts_rel`, called behind the test of its first pattern. -/
theorem try_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e_3d as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.geq) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_3
  · simp only [ite_true]
    exact case_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_4
  store_step with CtorSpec.eo__3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_poly_norm_rel_consts_rel.case_4
  step as ⟨e_v7, he_v7⟩
  store_step with Store.builtin_spec_is_neg s1 e_v7 (by rw [he_v7]; rfl) h_v5 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 he_v7 hinv1 e_v7 s1 v4 v6
  have h_ite_v14 := (show if_13_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s2 v7 v5 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_13_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    rcases Store.boolean_value_term h_v7 with ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩ | ⟨hx_8, hbv_8⟩
    · ite_branch hbv_8
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by rfl) hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 v7
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_8 h_v8)
    · ite_branch hbv_8
      step as ⟨e_v9, he_v9⟩
      store_step with Store.builtin_spec_neg s2 e_v9 (by rw [he_v9]; rfl) h_v5 hinv2 h64 as ⟨v9, s3, hinv3, h_v9⟩ growing hG carrying h_v2 dropping h_v5 h_v7 he_v9 e_v9 v5 v7
      step as ⟨e_v10, he_v10⟩
      store_step with Store.builtin_spec_is_neg s3 e_v10 (by rw [he_v10]; rfl) h_v9 hinv3 h64 as ⟨v10, s4, hinv4, h_v10⟩ growing hG carrying h_v2 dropping h_v9 he_v10 e_v10 v9
      have h_ite_v13 := (show if_12_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v10 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_12_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s4
        rcases Store.boolean_value_term h_v10 with ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩ | ⟨hx_11, hbv_11⟩
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 1#u32 (1) (by rfl) hinv4 h64 as ⟨v11, s5, hinv5, h_v11⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_true_rep _ hx_11 h_v11)
        · ite_branch hbv_11
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v12, s5, hinv5, h_v12⟩ growing hG carrying h_v2 dropping h_v10 v10
          ite_done hinv5 hG with (eo_ite_false_rep _ hx_11 h_v12)
        · ite_branch hbv_11
          ite_stuck hinv4 hG with hx_11)
      store_step with h_ite_v13 as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v2 dropping h_ite_v13 h_v10 v10
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_8 h_v13)
    · ite_branch hbv_8
      ite_stuck hinv2 hG with hx_8)
  store_step with h_ite_v14 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 dropping h_ite_v14 h_v5 h_v7 hinv2 s2 v5 v7
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_is_neg s3 e_v15 (by rw [he_v15]; rfl) h_v2 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v14 dropping he_v15 hinv3 e_v15 s3
  have h_ite_v22 := (show if_15_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s4 v15 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_15_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v15 with ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩ | ⟨hx_16, hbv_16⟩
    · ite_branch hbv_16
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
      store_step with Store.literal_int_neg_u32_spec s4 1#u32 (-1) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v14 dropping h_v15 v15
      ite_done hinv5 hG with (eo_ite_true_rep _ hx_16 h_v16)
    · ite_branch hbv_16
      step as ⟨e_v17, he_v17⟩
      store_step with Store.builtin_spec_neg s4 e_v17 (by rw [he_v17]; rfl) h_v2 hinv4 h64 as ⟨v17, s5, hinv5, h_v17⟩ growing hG carrying h_v14 dropping h_v15 h_v2 he_v17 e_v17 v15 v2
      step as ⟨e_v18, he_v18⟩
      store_step with Store.builtin_spec_is_neg s5 e_v18 (by rw [he_v18]; rfl) h_v17 hinv5 h64 as ⟨v18, s6, hinv6, h_v18⟩ growing hG carrying h_v14 dropping h_v17 he_v18 e_v18 v17
      have h_ite_v21 := (show if_14_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s6 v18 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_14_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 1#u32 (1) (by rfl) hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_true_rep _ hx_19 h_v19)
        · ite_branch hbv_19
          try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
          store_step with Store.literal_int_u32_spec s6 0#u32 (0) (by rfl) hinv6 h64 as ⟨v20, s7, hinv7, h_v20⟩ growing hG carrying h_v14 dropping h_v18 v18
          ite_done hinv7 hG with (eo_ite_false_rep _ hx_19 h_v20)
        · ite_branch hbv_19
          ite_stuck hinv6 hG with hx_19)
      store_step with h_ite_v21 as ⟨v21, s7, hinv7, h_v21⟩ growing hG carrying h_v14 dropping h_ite_v21 h_v18 v18
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_16 h_v21)
    · ite_branch hbv_16
      ite_stuck hinv4 hG with hx_16)
  store_step with h_ite_v22 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v14 dropping h_ite_v22 h_v15 h_v2 hinv4 s4 v15 v2
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_eq s5 e_v23 (by rw [he_v23]; rfl) h_v14 h_v22 hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying dropping h_v14 h_v22 he_v23 hinv5 e_v23 s5 v14 v22
  case_done hinv6 hG with h_v23 in EoCases.__is_poly_norm_rel_consts_rel.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 4 of `$is_poly_norm_rel_consts_rel`, called behind the test of its first pattern. -/
theorem try_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__3e as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.gt) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_poly_norm_rel_consts_rel.case_4
  · simp only [ite_true]
    exact case_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_poly_norm_rel_consts_rel.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_poly_norm_rel_consts_rel.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__is_poly_norm_rel_consts_rel.case_5 using hn_a0

/-- logos's `__is_poly_norm_rel_consts_rel` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __is_poly_norm_rel_consts_rel x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_poly_norm_rel_consts_rel.case_0 x_a0, EoCases.__is_poly_norm_rel_consts_rel.case_1 x_a0, EoCases.__is_poly_norm_rel_consts_rel.case_2 x_a0, EoCases.__is_poly_norm_rel_consts_rel.case_3 x_a0, EoCases.__is_poly_norm_rel_consts_rel.case_4 x_a0, EoCases.__is_poly_norm_rel_consts_rel.case_5 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __is_poly_norm_rel_consts_rel
  unfold EoCases.__is_poly_norm_rel_consts_rel.case_0 EoCases.__is_poly_norm_rel_consts_rel.case_1 EoCases.__is_poly_norm_rel_consts_rel.case_2 EoCases.__is_poly_norm_rel_consts_rel.case_3 EoCases.__is_poly_norm_rel_consts_rel.case_4 EoCases.__is_poly_norm_rel_consts_rel.case_5
  logos_eq

theorem body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_poly_norm_rel_consts_rel x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with try_2_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  case_step with try_3_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2
  case_step with try_4_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3
  case_step with case_5_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3 hc4
  body_stuck hinv6 hG using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5 in EoCases.__is_poly_norm_rel_consts_rel.case_0 EoCases.__is_poly_norm_rel_consts_rel.case_1 EoCases.__is_poly_norm_rel_consts_rel.case_2 EoCases.__is_poly_norm_rel_consts_rel.case_3 EoCases.__is_poly_norm_rel_consts_rel.case_4 EoCases.__is_poly_norm_rel_consts_rel.case_5

theorem eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel s1 a0) (fun s' t => Represents.rep s' t (__is_poly_norm_rel_consts_rel x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fpoly_5fnorm_5frel_5fconsts_5frel_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fquant_5fdt_5fsplit
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split.case_0
  pat_unapply h_a4 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split.case_0
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a4 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split.case_0
  store_step with ih.eo__24is_5fquant_5fdt_5fsplit_5fconj s2 a0 v5 a2 a3 v12 _ _ _ _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v5 h_a2 h_a3 h_v12 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v9 dropping h_v11 h_v12 h_v13 h_v5 hinv2 s2 v11 v12 v13 v5
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a0 h_a2 h_a3 h_v2 h_v9 h_v14 dropping hinv3 s3
  have h_req_v17 := (show requires_0_eo__24is_5fquant_5fdt_5fsplit s4 v14 v15 a0 v2 a2 a3 v9 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24is_5fquant_5fdt_5fsplit
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v14 v15 with h_v14 h_v15 using hinv4 hG
    req_stuck h_v14 as hq_v14 using hinv4 hG
    store_step with ih.eo__24is_5fquant_5fdt_5fsplit s4 a0 v2 a2 a3 v9 _ _ _ _ _ hinv4 h64 (hG.rem hrem) h_a0 h_v2 h_a2 h_a3 h_v9 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying dropping h_a0 h_a2 h_a3 h_v14 h_v15 h_v2 h_v9 hinv4 s4 v14 v15 v2 v9
    req_done hinv5 hG with h_v16 using hq_v14)
  store_step with h_req_v17 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying dropping h_a0 h_a2 h_a3 h_req_v17 h_v14 h_v15 h_v2 h_v9 hinv4 s4 v14 v15 v2 v9
  case_done hinv6 hG with h_v17 in EoCases.__is_quant_dt_split.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

set_option linter.internalConstructors false in
/-- Case 0 of `$is_quant_dt_split`, called behind the test of its first pattern. -/
theorem try_0_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24is_5fquant_5fdt_5fsplit
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split.case_0
  · simp only [ite_true]
    exact case_0_eo__24is_5fquant_5fdt_5fsplit_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_1_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fquant_5fdt_5fsplit
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 h_a4 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split.case_1
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a4 dropping h_a1 h_v0 hinv1 s1 v0
  pat_same a4 v1 with h_a4 h_v1 using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split.case_1
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a4 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__is_quant_dt_split.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

set_option linter.internalConstructors false in
/-- Case 1 of `$is_quant_dt_split`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5fquant_5fdt_5fsplit
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5fquant_5fdt_5fsplit_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_2_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_2_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24is_5fquant_5fdt_5fsplit
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split.case_2
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split.case_2
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  have h_req_v9 := (show requires_1_eo__24is_5fquant_5fdt_5fsplit s2 v2 v7 a0 v5 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s2.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_1_eo__24is_5fquant_5fdt_5fsplit
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s2
    req_same v2 v7 with h_v2 h_v7 using hinv2 hG
    req_stuck h_v2 as hq_v2 using hinv2 hG
    store_step with ih.eo__24is_5fquant_5fdt_5fsplit_5fconj s2 a0 v5 a2 a3 a4 _ _ _ _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v5 h_a2 h_a3 h_a4 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a0 h_a2 h_a3 h_a4 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
    req_done hinv3 hG with h_v8 using hq_v2)
  store_step with h_req_v9 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_req_v9 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  case_done hinv4 hG with h_v9 in EoCases.__is_quant_dt_split.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 2 of `$is_quant_dt_split`, called behind the test of its first pattern. -/
theorem try_2_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_2_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24is_5fquant_5fdt_5fsplit
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split.case_2
  · simp only [ite_true]
    exact case_2_eo__24is_5fquant_5fdt_5fsplit_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's `__is_quant_dt_split` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fquant_5fdt_5fsplit.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __is_quant_dt_split x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_quant_dt_split.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split.case_2 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __is_quant_dt_split
  unfold EoCases.__is_quant_dt_split.case_0 EoCases.__is_quant_dt_split.case_1 EoCases.__is_quant_dt_split.case_2
  logos_eq

theorem body_eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24is_5fquant_5fdt_5fsplit s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_quant_dt_split x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fquant_5fdt_5fsplit.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24is_5fquant_5fdt_5fsplit
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24is_5fquant_5fdt_5fsplit_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  case_step with try_1_eo__24is_5fquant_5fdt_5fsplit_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  case_step with try_2_eo__24is_5fquant_5fdt_5fsplit_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2 in EoCases.__is_quant_dt_split.case_0 EoCases.__is_quant_dt_split.case_1 EoCases.__is_quant_dt_split.case_2

theorem eo__24is_5fquant_5fdt_5fsplit_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fquant_5fdt_5fsplit.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24is_5fquant_5fdt_5fsplit
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 935#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24is_5fquant_5fdt_5fsplit s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__is_quant_dt_split x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_935 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      obtain rfl := Rep.functional hb4 (Represents.congr h_a4 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_935 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fquant_5fdt_5fsplit_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_0_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24is_5fquant_5fdt_5fsplit_5fconj
  have hG := Store.Grows.refl s
  pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__is_quant_dt_split_conj.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v2 h_v4 h_v5 dropping h_a2 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_unapply h_a4 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_0
  store_step with CtorSpec.eo_forall.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a4 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v5 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__is_quant_dt_split_conj.case_0
  pat_same v19 v5 with h_v19 h_v5 using hinv3 else hinv3 hG in EoCases.__is_quant_dt_split_conj.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v21, s4, hinv4, h_v21⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v5 h_v9 h_v16 dropping h_v18 h_v19 h_v20 hinv3 s3 v18 v19 v20
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s4 e_v22 (by rw [he_v22]; rfl) h_v21 h_v16 h_v5 hinv4 h64 (hG.rem hrem) (by not_left_tac) as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v9 h_v16 dropping h_v21 h_v5 he_v22 hinv4 e_v22 s4 v21 v5
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v9 h_v16 h_v22 dropping hinv5 s5
  have h_req_v28 := (show requires_0_eo__24is_5fquant_5fdt_5fsplit_5fconj s6 v22 v23 v16 v9 a0 a1 v2 a3 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24is_5fquant_5fdt_5fsplit_5fconj
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    req_same v22 v23 with h_v22 h_v23 using hinv6 hG
    req_stuck h_v22 as hq_v22 using hinv6 hG
    store_step with CtorSpec.eo_forall.constant s6 hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v9 h_v16 dropping h_v22 h_v23 hinv6 s6 v22 v23
    store_step with Store.apply_rep s7 v24 v16 _ _ hinv7 h64 h_v24 h_v16 (by ns_tac) (by ns_tac) as ⟨v25, s8, hinv8, h_v25⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 h_v9 dropping h_v16 h_v24 hinv7 s7 v16 v24
    store_step with Store.apply_rep s8 v25 v9 _ _ hinv8 h64 h_v25 h_v9 (by ns_tac) (by ns_tac) as ⟨v26, s9, hinv9, h_v26⟩ growing hG carrying h_a0 h_a1 h_a3 h_v2 dropping h_v25 h_v9 hinv8 s8 v25 v9
    store_step with ih.eo__24is_5fquant_5fdt_5fsplit_5fconj s9 a0 a1 v2 a3 v26 _ _ _ _ _ hinv9 h64 (hG.rem hrem) h_a0 h_a1 h_v2 h_a3 h_v26 as ⟨v27, s10, hinv10, h_v27⟩ growing hG carrying dropping h_a0 h_a1 h_a3 h_v2 h_v26 hinv9 s9 v2 v26
    req_done hinv10 hG with h_v27 using hq_v22)
  store_step with h_req_v28 as ⟨v28, s11, hinv11, h_v28⟩ growing hG carrying dropping h_req_v28 h_v16 h_v2 h_v22 h_v23 h_v9 hinv6 s6 v16 v2 v22 v23 v9
  case_done hinv11 hG with h_v28 in EoCases.__is_quant_dt_split_conj.case_0 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19

set_option linter.internalConstructors false in
/-- Case 0 of `$is_quant_dt_split_conj`, called behind the test of its first pattern. -/
theorem try_0_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_0_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_0 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24is_5fquant_5fdt_5fsplit_5fconj
  step with Store.head_is_spec s a2 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a2 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split_conj.case_0
  · simp only [ite_true]
    exact case_0_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_1_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_1_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24is_5fquant_5fdt_5fsplit_5fconj
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping
  pat_same a2 v0 with h_a2 h_v0 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_1
  pat_unapply h_a4 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_1
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_1
  store_step with CtorSpec.eo_forall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v5 h_v6 dropping h_a2 h_a4 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_1
  pat_unapply h_v6 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_1
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v12 h_v13 dropping h_v5 h_v6 h_v7 h_v9 hinv2 s2 v5 v6 v7 v9
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__is_quant_dt_split_conj.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v12 h_v14 hinv3 s3 v12 v14
  step as ⟨e_v16, he_v16⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s4 e_v16 (by rw [he_v16]; rfl) h_v15 h_v10 h_v13 hinv4 h64 (hG.rem hrem) (by not_left_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v15 he_v16 hinv4 e_v16 s4 v15
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s5 1#u32 (-1) (by rfl) hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 h_v16 dropping hinv5 s5
  have h_req_v32 := (show requires_3_eo__24is_5fquant_5fdt_5fsplit_5fconj s6 v16 v17 v13 a3 a1 v10 v3 a0 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_3_eo__24is_5fquant_5fdt_5fsplit_5fconj
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    req_same v16 v17 with h_v16 h_v17 using hinv6 hG
    req_stuck h_v16 as hq_v16 using hinv6 hG
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v16 h_v17 hinv6 s6 v16 v17
    store_step with Store.apply_rep s7 v18 v13 _ _ hinv7 h64 h_v18 h_v13 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v18 hinv7 s7 v18
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s8 hinv8 h64 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 h_v19 dropping hinv8 s8
    store_step with Store.apply_rep s9 v19 v20 _ _ hinv9 h64 h_v19 h_v20 (by ns_tac) (by ns_tac) as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v19 h_v20 hinv9 s9 v19 v20
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s10 hinv10 h64 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 h_v21 dropping hinv10 s10
    store_step with ih.eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec s11 a3 v21 v22 _ _ _ hinv11 h64 (hG.rem hrem) h_a3 h_v21 h_v22 as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 dropping h_v21 h_v22 hinv11 s11 v21 v22
    store_step with Store.literal_boolean_spec s12 false hinv12 h64 as ⟨v24, s13, hinv13, h_v24⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v10 h_v13 h_v23 dropping hinv12 s12
    have h_req_v31 := (show requires_2_eo__24is_5fquant_5fdt_5fsplit_5fconj s13 v23 v24 a1 v13 v10 v3 a0 a3 ⦃ r s' => s'.Inv ∧ s13.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold requires_2_eo__24is_5fquant_5fdt_5fsplit_5fconj
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s13
      req_same v23 v24 with h_v23 h_v24 using hinv13 hG
      req_stuck h_v23 as hq_v23 using hinv13 hG
      store_step with Store.apply_rep s13 a1 v13 _ _ hinv13 h64 h_a1 h_v13 (by ns_tac) (by ns_tac) as ⟨v25, s14, hinv14, h_v25⟩ growing hG carrying h_a0 h_a3 h_v3 h_v10 dropping h_a1 h_v13 h_v23 h_v24 hinv13 s13 v13 v23 v24
      store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s14 hinv14 h64 as ⟨v26, s15, hinv15, h_v26⟩ growing hG carrying h_a0 h_a3 h_v3 h_v10 h_v25 dropping hinv14 s14
      store_step with CtorSpec.eo_forall.constant s15 hinv15 h64 as ⟨v27, s16, hinv16, h_v27⟩ growing hG carrying h_a0 h_a3 h_v3 h_v10 h_v25 h_v26 dropping hinv15 s15
      store_step with Store.apply_rep s16 v27 v10 _ _ hinv16 h64 h_v27 h_v10 (by ns_tac) (by ns_tac) as ⟨v28, s17, hinv17, h_v28⟩ growing hG carrying h_a0 h_a3 h_v3 h_v25 h_v26 dropping h_v10 h_v27 hinv16 s16 v10 v27
      store_step with Store.apply_rep s17 v28 v3 _ _ hinv17 h64 h_v28 h_v3 (by ns_tac) (by ns_tac) as ⟨v29, s18, hinv18, h_v29⟩ growing hG carrying h_a0 h_a3 h_v25 h_v26 dropping h_v28 h_v3 hinv17 s17 v28 v3
      store_step with ih.eo__24is_5fquant_5fdt_5fsplit_5fconj s18 a0 v25 v26 a3 v29 _ _ _ _ _ hinv18 h64 (hG.rem hrem) h_a0 h_v25 h_v26 h_a3 h_v29 as ⟨v30, s19, hinv19, h_v30⟩ growing hG carrying dropping h_a0 h_a3 h_v25 h_v26 h_v29 hinv18 s18 v25 v26 v29
      req_done hinv19 hG with h_v30 using hq_v23)
    store_step with h_req_v31 as ⟨v31, s20, hinv20, h_v31⟩ growing hG carrying dropping h_a3 h_req_v31 h_v10 h_v13 h_v23 h_v24 h_v3 hinv13 s13 v10 v13 v23 v24 v3
    req_done hinv20 hG with h_v31 using hq_v16)
  store_step with h_req_v32 as ⟨v32, s21, hinv21, h_v32⟩ growing hG carrying dropping h_req_v32 h_v10 h_v13 h_v16 h_v17 h_v3 hinv6 s6 v10 v13 v16 v17 v3
  case_done hinv21 hG with h_v32 in EoCases.__is_quant_dt_split_conj.case_1 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v2 hn_v3 hn_v5 hn_v6 hn_v9 hn_v10 hn_v12 hn_v13

set_option linter.internalConstructors false in
/-- Case 1 of `$is_quant_dt_split_conj`, called behind the test of its first pattern. -/
theorem try_1_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_1_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24is_5fquant_5fdt_5fsplit_5fconj
  step with Store.head_is_spec s a2 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a2 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split_conj.case_1
  · simp only [ite_true]
    exact case_1_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_2_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_2_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24is_5fquant_5fdt_5fsplit_5fconj
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping
  pat_same a2 v0 with h_a2 h_v0 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_2
  pat_unapply h_a4 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_2
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_2
  store_step with CtorSpec.eo_forall.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v5 h_v6 dropping h_a2 h_a4 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__is_quant_dt_split_conj.case_2
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v6 dropping h_v5 h_v7 hinv2 s2 v5 v7
  pat_same v6 v8 with h_v6 h_v8 using hinv3 else hinv3 hG in EoCases.__is_quant_dt_split_conj.case_2
  store_step with ih.eo__24eo_5ftypeof s3 a1 _ hinv3 h64 (hG.rem hrem) h_a1 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 dropping h_v6 h_v8 hinv3 s3 v6 v8
  store_step with ih.eo__24eo_5ftypeof s4 a0 _ hinv4 h64 (hG.rem hrem) h_a0 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v9 dropping hinv4 s4
  have h_req_v23 := (show requires_5_eo__24is_5fquant_5fdt_5fsplit_5fconj s5 v9 v10 a0 a1 a3 v3 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_5_eo__24is_5fquant_5fdt_5fsplit_5fconj
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v9 v10 with h_v9 h_v10 using hinv5 hG
    req_stuck h_v9 as hq_v9 using hinv5 hG
    store_step with Store.literal_boolean_spec s5 false hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 dropping h_v10 h_v9 hinv5 s5 v10 v9
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a1 h_a3 h_v3 h_v11 dropping hinv6 s6
    store_step with Store.apply_rep s7 v12 a0 _ _ hinv7 h64 h_v12 h_a0 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_a3 h_v3 h_v11 dropping h_a0 h_v12 hinv7 s7 v12
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s8 hinv8 h64 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_a3 h_v3 h_v11 h_v13 dropping hinv8 s8
    store_step with Store.apply_rep s9 v13 v14 _ _ hinv9 h64 h_v13 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_a3 h_v3 h_v11 dropping h_v13 h_v14 hinv9 s9 v13 v14
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s10 hinv10 h64 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a1 h_a3 h_v3 h_v11 h_v15 dropping hinv10 s10
    store_step with Store.apply_rep s11 v16 a1 _ _ hinv11 h64 h_v16 h_a1 (by ns_tac) (by ns_tac) as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a3 h_v3 h_v11 h_v15 dropping h_a1 h_v16 hinv11 s11 v16
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s12 hinv12 h64 as ⟨v18, s13, hinv13, h_v18⟩ growing hG carrying h_a3 h_v3 h_v11 h_v15 h_v17 dropping hinv12 s12
    store_step with Store.apply_rep s13 v17 v18 _ _ hinv13 h64 h_v17 h_v18 (by ns_tac) (by ns_tac) as ⟨v19, s14, hinv14, h_v19⟩ growing hG carrying h_a3 h_v3 h_v11 h_v15 dropping h_v17 h_v18 hinv13 s13 v17 v18
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s14 hinv14 h64 as ⟨v20, s15, hinv15, h_v20⟩ growing hG carrying h_a3 h_v3 h_v11 h_v15 h_v19 dropping hinv14 s14
    store_step with ih.eo__24substitute_5fsimul_5frec s15 v11 a3 v15 v19 v20 _ _ _ _ _ hinv15 h64 (hG.rem hrem) h_v11 h_a3 h_v15 h_v19 h_v20 as ⟨v21, s16, hinv16, h_v21⟩ growing hG carrying h_v3 dropping h_a3 h_v11 h_v15 h_v19 h_v20 hinv15 s15 v11 v15 v19 v20
    step as ⟨e_v22, he_v22⟩
    store_step with Store.builtin_spec_eq s16 e_v22 (by rw [he_v22]; rfl) h_v21 h_v3 hinv16 h64 as ⟨v22, s17, hinv17, h_v22⟩ growing hG carrying dropping h_v21 h_v3 he_v22 hinv16 e_v22 s16 v21 v3
    req_done hinv17 hG with h_v22 using hq_v9)
  store_step with h_req_v23 as ⟨v23, s18, hinv18, h_v23⟩ growing hG carrying dropping h_a0 h_a1 h_req_v23 h_v10 h_v3 h_v9 hinv5 s5 v10 v3 v9
  case_done hinv18 hG with h_v23 in EoCases.__is_quant_dt_split_conj.case_2 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hn_v2 hn_v3 hn_v5 hn_v6

set_option linter.internalConstructors false in
/-- Case 2 of `$is_quant_dt_split_conj`, called behind the test of its first pattern. -/
theorem try_2_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_2_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24is_5fquant_5fdt_5fsplit_5fconj
  step with Store.head_is_spec s a2 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a2 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split_conj.case_2
  · simp only [ite_true]
    exact case_2_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

theorem case_3_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    case_3_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24is_5fquant_5fdt_5fsplit_5fconj
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 dropping
  pat_same a2 v0 with h_a2 h_v0 using hinv1 else hinv1 hG in EoCases.__is_quant_dt_split_conj.case_3
  store_step with ih.eo__24eo_5ftypeof s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_a2 h_v0 hinv1 s1 v0
  store_step with ih.eo__24eo_5ftypeof s2 a0 _ hinv2 h64 (hG.rem hrem) h_a0 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v1 dropping hinv2 s2
  have h_req_v15 := (show requires_6_eo__24is_5fquant_5fdt_5fsplit_5fconj s3 v1 v2 a0 a1 a3 a4 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_6_eo__24is_5fquant_5fdt_5fsplit_5fconj
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v1 v2 with h_v1 h_v2 using hinv3 hG
    req_stuck h_v1 as hq_v1 using hinv3 hG
    store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 dropping h_v1 h_v2 hinv3 s3 v1 v2
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a3 h_a4 h_v3 dropping hinv4 s4
    store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 h_a3 h_a4 h_v3 dropping h_a0 h_v4 hinv5 s5 v4
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s6 hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a1 h_a3 h_a4 h_v3 h_v5 dropping hinv6 s6
    store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a1 h_a3 h_a4 h_v3 dropping h_v5 h_v6 hinv7 s7 v5 v6
    store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s8 hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a1 h_a3 h_a4 h_v3 h_v7 dropping hinv8 s8
    store_step with Store.apply_rep s9 v8 a1 _ _ hinv9 h64 h_v8 h_a1 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a3 h_a4 h_v3 h_v7 dropping h_a1 h_v8 hinv9 s9 v8
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s10 hinv10 h64 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a3 h_a4 h_v3 h_v7 h_v9 dropping hinv10 s10
    store_step with Store.apply_rep s11 v9 v10 _ _ hinv11 h64 h_v9 h_v10 (by ns_tac) (by ns_tac) as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a3 h_a4 h_v3 h_v7 dropping h_v10 h_v9 hinv11 s11 v10 v9
    store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a3 h_a4 h_v3 h_v7 h_v11 dropping hinv12 s12
    store_step with ih.eo__24substitute_5fsimul_5frec s13 v3 a3 v7 v11 v12 _ _ _ _ _ hinv13 h64 (hG.rem hrem) h_v3 h_a3 h_v7 h_v11 h_v12 as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a4 dropping h_a3 h_v11 h_v12 h_v3 h_v7 hinv13 s13 v11 v12 v3 v7
    step as ⟨e_v14, he_v14⟩
    store_step with Store.builtin_spec_eq s14 e_v14 (by rw [he_v14]; rfl) h_v13 h_a4 hinv14 h64 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying dropping h_a4 h_v13 he_v14 hinv14 e_v14 s14 v13
    req_done hinv15 hG with h_v14 using hq_v1)
  store_step with h_req_v15 as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying dropping h_a0 h_a1 h_req_v15 h_v1 h_v2 hinv3 s3 v1 v2
  case_done hinv16 hG with h_v15 in EoCases.__is_quant_dt_split_conj.case_3 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

set_option linter.internalConstructors false in
/-- Case 3 of `$is_quant_dt_split_conj`, called behind the test of its first pattern. -/
theorem try_3_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    try_3_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24is_5fquant_5fdt_5fsplit_5fconj
  step with Store.head_is_spec s a2 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a2 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a2.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__is_quant_dt_split_conj.case_3
  · simp only [ite_true]
    exact case_3_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4

/-- logos's fall-through helpers of `__is_quant_dt_split_conj`, each the program's cases from its first on. -/
theorem eo__24is_5fquant_5fdt_5fsplit_5fconj.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) (hn_a4 : x_a4 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___is_quant_dt_split_conj x_a0 x_a1 x_a2 x_a3 x_a4 =
      firstSome [EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___is_quant_dt_split_conj
  unfold EoCases.__is_quant_dt_split_conj.case_1 EoCases.__is_quant_dt_split_conj.case_2 EoCases.__is_quant_dt_split_conj.case_3
  logos_eq_deep

/-- logos's `__is_quant_dt_split_conj` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24is_5fquant_5fdt_5fsplit_5fconj.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) (hw_a4 : Valid.valid x_a4) :
    __is_quant_dt_split_conj x_a0 x_a1 x_a2 x_a3 x_a4 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else if x_a4 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__is_quant_dt_split_conj.case_0 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split_conj.case_1 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split_conj.case_2 x_a0 x_a1 x_a2 x_a3 x_a4, EoCases.__is_quant_dt_split_conj.case_3 x_a0 x_a1 x_a2 x_a3 x_a4] HasStuck.stuck) := by
  conv => lhs; unfold __is_quant_dt_split_conj
  unfold EoCases.__is_quant_dt_split_conj.case_0
  have hn := eo__24is_5fquant_5fdt_5fsplit_5fconj.helper_1
  logos_eq_deep

theorem body_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 a4 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (x_a4 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (h_a4 : Represents.rep s a4 x_a4) :
    body_eo__24is_5fquant_5fdt_5fsplit_5fconj s a0 a1 a2 a3 a4 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__is_quant_dt_split_conj x_a0 x_a1 x_a2 x_a3 x_a4)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24is_5fquant_5fdt_5fsplit_5fconj.rust_eq x_a0 x_a1 x_a2 x_a3 x_a4 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3) (by valid_tac hinv h_a4)]
  unfold body_eo__24is_5fquant_5fdt_5fsplit_5fconj
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  stuck_check h_a4 : x_a4 as hn_a4 else hinv hG
  case_step with try_0_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
  case_step with try_1_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0
  case_step with try_2_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s2 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1
  case_step with try_3_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec n ih s3 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 h_a3 h_a4 hn_a0 hn_a1 hn_a2 hn_a3 hn_a4
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 h_a4 using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2
  body_stuck hinv4 hG using hn_a0 hn_a1 hn_a2 hn_a3 hn_a4 hc0 hc1 hc2 hc3 in EoCases.__is_quant_dt_split_conj.case_0 EoCases.__is_quant_dt_split_conj.case_1 EoCases.__is_quant_dt_split_conj.case_2 EoCases.__is_quant_dt_split_conj.case_3

theorem eo__24is_5fquant_5fdt_5fsplit_5fconj_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24is_5fquant_5fdt_5fsplit_5fconj.Spec n := by
  intro s a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 h_a4
  unfold eo__24is_5fquant_5fdt_5fsplit_5fconj
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 936#u32 _ [a0, a1, a2, a3, a4] rfl
    (fun s1 => body_eo__24is_5fquant_5fdt_5fsplit_5fconj s1 a0 a1 a2 a3 a4) (fun s' t => Represents.rep s' t (__is_quant_dt_split_conj x_a0 x_a1 x_a2 x_a3 x_a4))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, b4, y0, y1, y2, y3, y4, hargs, hb0, hb1, hb2, hb3, hb4, hr⟩ := ProgramSem.of_936 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      obtain rfl := Rep.functional hb4 (Represents.congr h_a4 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_936 ⟨a0, a1, a2, a3, a4, x_a0, x_a1, x_a2, x_a3, x_a4, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, Rep.mono hpre h_a4, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24is_5fquant_5fdt_5fsplit_5fconj_spec m (ih m hm) s1 a0 a1 a2 a3 a4 x_a0 x_a1 x_a2 x_a3 x_a4 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn) (by congr_one h_a4 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
