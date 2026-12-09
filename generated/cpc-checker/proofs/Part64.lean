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

theorem case_0_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24mvar_5fmul_5fmvar
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__mvar_mul_mvar.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__mvar_mul_mvar.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__mvar_mul_mvar.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__mvar_mul_mvar.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__mvar_mul_mvar.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__mvar_mul_mvar.case_0
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_cmp s2 e_v14 (by rw [he_v14]; rfl) h_v12 h_v5 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  have h_ite_v29 := (show if_0_eo__24mvar_5fmul_5fmvar s3 v14 v5 v12 v9 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24mvar_5fmul_5fmvar
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v14 with ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩ | ⟨hx_15, hbv_15⟩
    · ite_branch hbv_15
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v14 v14
      store_step with Store.apply_rep s4 v15 v5 _ _ hinv4 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v15 v15
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v16 dropping
      store_step with Store.apply_rep s6 v17 v12 _ _ hinv6 h64 h_v17 h_v12 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v16 dropping h_v17 v17
      store_step with Store.apply_rep s7 v18 v9 _ _ hinv7 h64 h_v18 h_v9 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v16 dropping h_v18 v18
      store_step with ih.eo__24mvar_5fmul_5fmvar s8 v2 v19 _ _ hinv8 h64 (hG.rem hrem) h_v2 h_v19 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v16 dropping h_v19 v19
      store_step with Store.apply_mk_rep s9 v16 v20 _ _ hinv9 h64 h_v16 h_v20 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v16 h_v20 v16 v20
      ite_done hinv10 hG with (eo_ite_true_rep _ hx_15 h_v21)
    · ite_branch hbv_15
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s3 hinv3 h64 as ⟨v22, s4, hinv4, h_v22⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v14 v14
      store_step with Store.apply_rep s4 v22 v12 _ _ hinv4 h64 h_v22 h_v12 (by ns_tac) (by ns_tac) as ⟨v23, s5, hinv5, h_v23⟩ growing hG carrying h_v2 h_v5 h_v9 dropping h_v12 h_v22 v12 v22
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v24, s6, hinv6, h_v24⟩ growing hG carrying h_v2 h_v5 h_v9 h_v23 dropping hinv5 s5
      store_step with Store.apply_rep s6 v24 v5 _ _ hinv6 h64 h_v24 h_v5 (by ns_tac) (by ns_tac) as ⟨v25, s7, hinv7, h_v25⟩ growing hG carrying h_v2 h_v9 h_v23 dropping h_v24 h_v5 hinv6 s6 v24 v5
      store_step with Store.apply_rep s7 v25 v2 _ _ hinv7 h64 h_v25 h_v2 (by ns_tac) (by ns_tac) as ⟨v26, s8, hinv8, h_v26⟩ growing hG carrying h_v9 h_v23 dropping h_v2 h_v25 hinv7 s7 v2 v25
      store_step with ih.eo__24mvar_5fmul_5fmvar s8 v26 v9 _ _ hinv8 h64 (hG.rem hrem) h_v26 h_v9 as ⟨v27, s9, hinv9, h_v27⟩ growing hG carrying h_v23 dropping h_v26 h_v9 hinv8 s8 v26 v9
      store_step with Store.apply_mk_rep s9 v23 v27 _ _ hinv9 h64 h_v23 h_v27 as ⟨v28, s10, hinv10, h_v28⟩ growing hG carrying dropping h_v23 h_v27 hinv9 s9 v23 v27
      ite_done hinv10 hG with (eo_ite_false_rep _ hx_15 h_v28)
    · ite_branch hbv_15
      ite_stuck hinv3 hG with hx_15)
  store_step with h_ite_v29 as ⟨v29, s4, hinv4, h_v29⟩ growing hG carrying dropping h_ite_v29 h_v12 h_v14 h_v2 h_v5 h_v9 hinv3 s3 v12 v14 v2 v5 v9
  case_done hinv4 hG with h_v29 in EoCases.__mvar_mul_mvar.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

set_option linter.internalConstructors false in
/-- Case 0 of `$mvar_mul_mvar`, called behind the test of its first pattern. -/
theorem try_0_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24mvar_5fmul_5fmvar
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__mvar_mul_mvar.case_0
  · simp only [ite_true]
    exact case_0_eo__24mvar_5fmul_5fmvar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24mvar_5fmul_5fmvar
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__mvar_mul_mvar.case_1
  case_done hinv1 hG with h_a0 in EoCases.__mvar_mul_mvar.case_1 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 1 of `$mvar_mul_mvar`, called behind the test of its first pattern. -/
theorem try_1_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24mvar_5fmul_5fmvar
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__mvar_mul_mvar.case_1
  · simp only [ite_true]
    exact case_1_eo__24mvar_5fmul_5fmvar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24mvar_5fmul_5fmvar
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__mvar_mul_mvar.case_2
  case_done hinv1 hG with h_a1 in EoCases.__mvar_mul_mvar.case_2 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 2 of `$mvar_mul_mvar`, called behind the test of its first pattern. -/
theorem try_2_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__mvar_mul_mvar.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__mvar_mul_mvar.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24mvar_5fmul_5fmvar
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__mvar_mul_mvar.case_2
  · simp only [ite_true]
    exact case_2_eo__24mvar_5fmul_5fmvar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__mvar_mul_mvar` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24mvar_5fmul_5fmvar.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __mvar_mul_mvar x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__mvar_mul_mvar.case_0 x_a0 x_a1, EoCases.__mvar_mul_mvar.case_1 x_a0 x_a1, EoCases.__mvar_mul_mvar.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __mvar_mul_mvar
  unfold EoCases.__mvar_mul_mvar.case_0 EoCases.__mvar_mul_mvar.case_1 EoCases.__mvar_mul_mvar.case_2
  logos_eq

theorem body_eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24mvar_5fmul_5fmvar s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__mvar_mul_mvar x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24mvar_5fmul_5fmvar.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24mvar_5fmul_5fmvar
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24mvar_5fmul_5fmvar_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24mvar_5fmul_5fmvar_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24mvar_5fmul_5fmvar_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__mvar_mul_mvar.case_0 EoCases.__mvar_mul_mvar.case_1 EoCases.__mvar_mul_mvar.case_2

theorem eo__24mvar_5fmul_5fmvar_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24mvar_5fmul_5fmvar.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24mvar_5fmul_5fmvar
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 980#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24mvar_5fmul_5fmvar s1 a0 a1) (fun s' t => Represents.rep s' t (__mvar_mul_mvar x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_980 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_980 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24mvar_5fmul_5fmvar_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24pair_5ffirst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24pair_5ffirst s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__pair_first.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__pair_first.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24pair_5ffirst
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__pair_first.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__pair_first.case_0
  store_step with CtorSpec.eo__40_40pair.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__pair_first.case_0
  case_done hinv1 hG with h_v5 in EoCases.__pair_first.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 0 of `$pair_first`, called behind the test of its first pattern. -/
theorem try_0_eo__24pair_5ffirst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24pair_5ffirst s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__pair_first.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__pair_first.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24pair_5ffirst
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40pair as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_pair) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__pair_first.case_0
  · simp only [ite_true]
    exact case_0_eo__24pair_5ffirst_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__pair_first` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24pair_5ffirst.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __pair_first x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__pair_first.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __pair_first
  unfold EoCases.__pair_first.case_0
  logos_eq

theorem body_eo__24pair_5ffirst_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24pair_5ffirst s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__pair_first x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24pair_5ffirst.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24pair_5ffirst
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24pair_5ffirst_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__pair_first.case_0

theorem eo__24pair_5ffirst_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24pair_5ffirst.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24pair_5ffirst
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24pair_5ffirst s1 a0) (fun s' t => Represents.rep s' t (__pair_first x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24pair_5ffirst_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24pair_5fsecond_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24pair_5fsecond s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__pair_second.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__pair_second.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24pair_5fsecond
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__pair_second.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__pair_second.case_0
  store_step with CtorSpec.eo__40_40pair.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__pair_second.case_0
  case_done hinv1 hG with h_v2 in EoCases.__pair_second.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 0 of `$pair_second`, called behind the test of its first pattern. -/
theorem try_0_eo__24pair_5fsecond_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24pair_5fsecond s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__pair_second.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__pair_second.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24pair_5fsecond
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40pair as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_pair) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__pair_second.case_0
  · simp only [ite_true]
    exact case_0_eo__24pair_5fsecond_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__pair_second` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24pair_5fsecond.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __pair_second x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__pair_second.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __pair_second
  unfold EoCases.__pair_second.case_0
  logos_eq

theorem body_eo__24pair_5fsecond_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24pair_5fsecond s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__pair_second x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24pair_5fsecond.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24pair_5fsecond
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24pair_5fsecond_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__pair_second.case_0

theorem eo__24pair_5fsecond_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24pair_5fsecond.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24pair_5fsecond
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24pair_5fsecond s1 a0) (fun s' t => Represents.rep s' t (__pair_second x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24pair_5fsecond_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fadd
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_add.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_add.case_0
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_add.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__poly_add.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__poly_add.case_0
  store_step with CtorSpec.eo__40_40mon.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__poly_add.case_0
  pat_unapply h_a1 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__poly_add.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__poly_add.case_0
  store_step with CtorSpec.eo__40_40poly.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v18 h_v19 dropping h_a1 h_v11 h_v13 h_v15 hinv2 s2 v11 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__poly_add.case_0
  pat_unapply h_v19 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__poly_add.case_0
  pat_unapply h_v22 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__poly_add.case_0
  store_step with CtorSpec.eo__40_40mon.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v25 h_v26 dropping h_v18 h_v19 h_v20 h_v22 hinv3 s3 v18 v19 v20 v22
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__poly_add.case_0
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_eq s4 e_v28 (by rw [he_v28]; rfl) h_v12 h_v26 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v25 h_v27 he_v28 hinv4 e_v28 s4 v25 v27
  have h_ite_v71 := (show if_4_eo__24poly_5fadd s5 v28 v9 v23 v2 v16 v12 v26 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_4_eo__24poly_5fadd
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
    · ite_branch hbv_29
      step as ⟨e_v29, he_v29⟩
      store_step with Store.builtin_spec_add s5 e_v29 (by rw [he_v29]; rfl) h_v9 h_v23 hinv5 h64 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v28 he_v29 e_v29 v28
      try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, num.Rational.from_integers_spec, Std.bind_ok]
      try rw [ite_eq_right (by simp)]
      store_step with Store.literal_rational_spec s6 _ hinv6 h64 as ⟨v31, s7, hinv7, h_v31⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v29 dropping
      replace h_v31 := Represents.rep_of_eq h_v31 (y := Eo.Term.Rational (SmtEval.native_mk_rational (0) (1))) (by simp [SmtEval.native_mk_rational])
      step as ⟨e_v32, he_v32⟩
      store_step with Store.builtin_spec_eq s7 e_v32 (by rw [he_v32]; rfl) h_v29 h_v31 hinv7 h64 as ⟨v32, s8, hinv8, h_v32⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v29 h_v31 he_v32 e_v32 v29 v31
      have h_ite_v42 := (show if_0_eo__24poly_5fadd s8 v32 v2 v16 v12 v9 v23 ⦃ r s' => s'.Inv ∧ s8.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_0_eo__24poly_5fadd
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s8
        rcases Store.boolean_value_term h_v32 with ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩ | ⟨hx_33, hbv_33⟩
        · ite_branch hbv_33
          store_step with ih.eo__24poly_5fadd s8 v2 v16 _ _ hinv8 h64 (hG.rem hrem) h_v2 h_v16 as ⟨v33, s9, hinv9, h_v33⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v32 v32
          ite_done hinv9 hG with (eo_ite_true_rep _ hx_33 h_v33)
        · ite_branch hbv_33
          store_step with CtorSpec.eo__40_40poly.constant s8 hinv8 h64 as ⟨v34, s9, hinv9, h_v34⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v32 v32
          store_step with CtorSpec.eo__40_40mon.constant s9 hinv9 h64 as ⟨v35, s10, hinv10, h_v35⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v34 dropping
          store_step with Store.apply_rep s10 v35 v12 _ _ hinv10 h64 h_v35 h_v12 (by ns_tac) (by ns_tac) as ⟨v36, s11, hinv11, h_v36⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v34 dropping h_v35 v35
          step as ⟨e_v37, he_v37⟩
          store_step with Store.builtin_spec_add s11 e_v37 (by rw [he_v37]; rfl) h_v9 h_v23 hinv11 h64 as ⟨v37, s12, hinv12, h_v37⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v34 h_v36 dropping he_v37 e_v37
          store_step with Store.apply_mk_rep s12 v36 v37 _ _ hinv12 h64 h_v36 h_v37 as ⟨v38, s13, hinv13, h_v38⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v34 dropping h_v36 h_v37 v36 v37
          store_step with Store.apply_mk_rep s13 v34 v38 _ _ hinv13 h64 h_v34 h_v38 as ⟨v39, s14, hinv14, h_v39⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v34 h_v38 v34 v38
          store_step with ih.eo__24poly_5fadd s14 v2 v16 _ _ hinv14 h64 (hG.rem hrem) h_v2 h_v16 as ⟨v40, s15, hinv15, h_v40⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v39 dropping
          store_step with Store.apply_mk_rep s15 v39 v40 _ _ hinv15 h64 h_v39 h_v40 as ⟨v41, s16, hinv16, h_v41⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v39 h_v40 v39 v40
          ite_done hinv16 hG with (eo_ite_false_rep _ hx_33 h_v41)
        · ite_branch hbv_33
          ite_stuck hinv8 hG with hx_33)
      store_step with h_ite_v42 as ⟨v42, s9, hinv9, h_v42⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_ite_v42 h_v32 v32
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_29 h_v42)
    · ite_branch hbv_29
      step as ⟨e_v43, he_v43⟩
      store_step with Store.builtin_spec_cmp s5 e_v43 (by rw [he_v43]; rfl) h_v26 h_v12 hinv5 h64 as ⟨v43, s6, hinv6, h_v43⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v28 he_v43 e_v43 v28
      have h_ite_v70 := (show if_3_eo__24poly_5fadd s6 v43 v12 v9 v26 v23 v16 v2 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold if_3_eo__24poly_5fadd
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s6
        rcases Store.boolean_value_term h_v43 with ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩ | ⟨hx_44, hbv_44⟩
        · ite_branch hbv_44
          store_step with CtorSpec.eo__40_40poly.constant s6 hinv6 h64 as ⟨v44, s7, hinv7, h_v44⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v43 v43
          store_step with CtorSpec.eo__40_40mon.constant s7 hinv7 h64 as ⟨v45, s8, hinv8, h_v45⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v44 dropping
          store_step with Store.apply_rep s8 v45 v12 _ _ hinv8 h64 h_v45 h_v12 (by ns_tac) (by ns_tac) as ⟨v46, s9, hinv9, h_v46⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v44 dropping h_v45 v45
          store_step with Store.apply_rep s9 v46 v9 _ _ hinv9 h64 h_v46 h_v9 (by ns_tac) (by ns_tac) as ⟨v47, s10, hinv10, h_v47⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v44 dropping h_v46 v46
          store_step with Store.apply_rep s10 v44 v47 _ _ hinv10 h64 h_v44 h_v47 (by ns_tac) (by ns_tac) as ⟨v48, s11, hinv11, h_v48⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v44 h_v47 v44 v47
          store_step with CtorSpec.eo__40_40poly.constant s11 hinv11 h64 as ⟨v49, s12, hinv12, h_v49⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 dropping
          store_step with CtorSpec.eo__40_40mon.constant s12 hinv12 h64 as ⟨v50, s13, hinv13, h_v50⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 h_v49 dropping
          store_step with Store.apply_rep s13 v50 v26 _ _ hinv13 h64 h_v50 h_v26 (by ns_tac) (by ns_tac) as ⟨v51, s14, hinv14, h_v51⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 h_v49 dropping h_v50 v50
          store_step with Store.apply_rep s14 v51 v23 _ _ hinv14 h64 h_v51 h_v23 (by ns_tac) (by ns_tac) as ⟨v52, s15, hinv15, h_v52⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 h_v49 dropping h_v51 v51
          store_step with Store.apply_rep s15 v49 v52 _ _ hinv15 h64 h_v49 h_v52 (by ns_tac) (by ns_tac) as ⟨v53, s16, hinv16, h_v53⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 dropping h_v49 h_v52 v49 v52
          store_step with Store.apply_rep s16 v53 v16 _ _ hinv16 h64 h_v53 h_v16 (by ns_tac) (by ns_tac) as ⟨v54, s17, hinv17, h_v54⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 dropping h_v53 v53
          store_step with ih.eo__24poly_5fadd s17 v2 v54 _ _ hinv17 h64 (hG.rem hrem) h_v2 h_v54 as ⟨v55, s18, hinv18, h_v55⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v48 dropping h_v54 v54
          store_step with Store.apply_mk_rep s18 v48 v55 _ _ hinv18 h64 h_v48 h_v55 as ⟨v56, s19, hinv19, h_v56⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v48 h_v55 v48 v55
          ite_done hinv19 hG with (eo_ite_true_rep _ hx_44 h_v56)
        · ite_branch hbv_44
          store_step with CtorSpec.eo__40_40poly.constant s6 hinv6 h64 as ⟨v57, s7, hinv7, h_v57⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 dropping h_v43 v43
          store_step with CtorSpec.eo__40_40mon.constant s7 hinv7 h64 as ⟨v58, s8, hinv8, h_v58⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v26 h_v57 dropping
          store_step with Store.apply_rep s8 v58 v26 _ _ hinv8 h64 h_v58 h_v26 (by ns_tac) (by ns_tac) as ⟨v59, s9, hinv9, h_v59⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v23 h_v57 dropping h_v26 h_v58 hinv8 s8 v26 v58
          store_step with Store.apply_rep s9 v59 v23 _ _ hinv9 h64 h_v59 h_v23 (by ns_tac) (by ns_tac) as ⟨v60, s10, hinv10, h_v60⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v57 dropping h_v23 h_v59 hinv9 s9 v23 v59
          store_step with Store.apply_rep s10 v57 v60 _ _ hinv10 h64 h_v57 h_v60 (by ns_tac) (by ns_tac) as ⟨v61, s11, hinv11, h_v61⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 dropping h_v57 h_v60 hinv10 s10 v57 v60
          store_step with CtorSpec.eo__40_40poly.constant s11 hinv11 h64 as ⟨v62, s12, hinv12, h_v62⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v61 dropping hinv11 s11
          store_step with CtorSpec.eo__40_40mon.constant s12 hinv12 h64 as ⟨v63, s13, hinv13, h_v63⟩ growing hG carrying h_v2 h_v9 h_v12 h_v16 h_v61 h_v62 dropping hinv12 s12
          store_step with Store.apply_rep s13 v63 v12 _ _ hinv13 h64 h_v63 h_v12 (by ns_tac) (by ns_tac) as ⟨v64, s14, hinv14, h_v64⟩ growing hG carrying h_v2 h_v9 h_v16 h_v61 h_v62 dropping h_v12 h_v63 hinv13 s13 v12 v63
          store_step with Store.apply_rep s14 v64 v9 _ _ hinv14 h64 h_v64 h_v9 (by ns_tac) (by ns_tac) as ⟨v65, s15, hinv15, h_v65⟩ growing hG carrying h_v2 h_v16 h_v61 h_v62 dropping h_v64 h_v9 hinv14 s14 v64 v9
          store_step with Store.apply_rep s15 v62 v65 _ _ hinv15 h64 h_v62 h_v65 (by ns_tac) (by ns_tac) as ⟨v66, s16, hinv16, h_v66⟩ growing hG carrying h_v2 h_v16 h_v61 dropping h_v62 h_v65 hinv15 s15 v62 v65
          store_step with Store.apply_rep s16 v66 v2 _ _ hinv16 h64 h_v66 h_v2 (by ns_tac) (by ns_tac) as ⟨v67, s17, hinv17, h_v67⟩ growing hG carrying h_v16 h_v61 dropping h_v2 h_v66 hinv16 s16 v2 v66
          store_step with ih.eo__24poly_5fadd s17 v67 v16 _ _ hinv17 h64 (hG.rem hrem) h_v67 h_v16 as ⟨v68, s18, hinv18, h_v68⟩ growing hG carrying h_v61 dropping h_v16 h_v67 hinv17 s17 v16 v67
          store_step with Store.apply_mk_rep s18 v61 v68 _ _ hinv18 h64 h_v61 h_v68 as ⟨v69, s19, hinv19, h_v69⟩ growing hG carrying dropping h_v61 h_v68 hinv18 s18 v61 v68
          ite_done hinv19 hG with (eo_ite_false_rep _ hx_44 h_v69)
        · ite_branch hbv_44
          ite_stuck hinv6 hG with hx_44)
      store_step with h_ite_v70 as ⟨v70, s7, hinv7, h_v70⟩ growing hG carrying dropping h_ite_v70 h_v12 h_v16 h_v2 h_v23 h_v26 h_v43 h_v9 v12 v16 v2 v23 v26 v43 v9
      ite_done hinv7 hG with (eo_ite_false_rep _ hx_29 h_v70)
    · ite_branch hbv_29
      ite_stuck hinv5 hG with hx_29)
  store_step with h_ite_v71 as ⟨v71, s6, hinv6, h_v71⟩ growing hG carrying dropping h_ite_v71 h_v12 h_v16 h_v2 h_v23 h_v26 h_v28 h_v9 hinv5 s5 v12 v16 v2 v23 v26 v28 v9
  case_done hinv6 hG with h_v71 in EoCases.__poly_add.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23 hn_v25 hn_v26

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_add`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fadd
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_add.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fadd
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_add.case_1
  case_done hinv1 hG with h_a1 in EoCases.__poly_add.case_1 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_add`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fadd
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_add.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24poly_5fadd
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_add.case_2
  case_done hinv1 hG with h_a0 in EoCases.__poly_add.case_2 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 2 of `$poly_add`, called behind the test of its first pattern. -/
theorem try_2_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_add.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_add.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24poly_5fadd
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_add.case_2
  · simp only [ite_true]
    exact case_2_eo__24poly_5fadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_add` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fadd.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_add x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_add.case_0 x_a0 x_a1, EoCases.__poly_add.case_1 x_a0 x_a1, EoCases.__poly_add.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_add
  unfold EoCases.__poly_add.case_0 EoCases.__poly_add.case_1 EoCases.__poly_add.case_2
  logos_eq

theorem body_eo__24poly_5fadd_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fadd s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_add x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fadd.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fadd
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fadd_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24poly_5fadd_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24poly_5fadd_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__poly_add.case_0 EoCases.__poly_add.case_1 EoCases.__poly_add.case_2

theorem eo__24poly_5fadd_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fadd.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fadd
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24poly_5fadd s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_add x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fadd_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fmerge_5fpairs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fmerge_5fpairs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_merge_pairs.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_merge_pairs.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fmerge_5fpairs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_merge_pairs.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_merge_pairs.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_merge_pairs.case_0
  pat_unapply h_v2 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__poly_merge_pairs.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__poly_merge_pairs.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v5 h_v9 h_v11 h_v12 dropping h_v2 h_v4 h_v6 h_v8 hinv1 s1 v2 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__poly_merge_pairs.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with ih.eo__24poly_5fadd s3 v5 v12 _ _ hinv3 h64 (hG.rem hrem) h_v5 h_v12 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v9 h_v14 dropping h_v12 h_v5 hinv3 s3 v12 v5
  store_step with Store.apply_mk_rep s4 v14 v15 _ _ hinv4 h64 h_v14 h_v15 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v9 dropping h_v14 h_v15 hinv4 s4 v14 v15
  store_step with ih.eo__24poly_5fmerge_5fpairs s5 v9 _ hinv5 h64 (hG.rem hrem) h_v9 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v16 dropping h_v9 hinv5 s5 v9
  store_step with Store.apply_mk_rep s6 v16 v17 _ _ hinv6 h64 h_v16 h_v17 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying dropping h_v16 h_v17 hinv6 s6 v16 v17
  case_done hinv7 hG with h_v18 in EoCases.__poly_merge_pairs.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_merge_pairs`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fmerge_5fpairs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fmerge_5fpairs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_merge_pairs.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_merge_pairs.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fmerge_5fpairs
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_merge_pairs.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fmerge_5fpairs_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24poly_5fmerge_5fpairs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fmerge_5fpairs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_merge_pairs.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_merge_pairs.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fmerge_5fpairs
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__poly_merge_pairs.case_1 using hn_a0

/-- logos's `__poly_merge_pairs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fmerge_5fpairs.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __poly_merge_pairs x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_merge_pairs.case_0 x_a0, EoCases.__poly_merge_pairs.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __poly_merge_pairs
  unfold EoCases.__poly_merge_pairs.case_0 EoCases.__poly_merge_pairs.case_1
  logos_eq

theorem body_eo__24poly_5fmerge_5fpairs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24poly_5fmerge_5fpairs s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_merge_pairs x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fmerge_5fpairs.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24poly_5fmerge_5fpairs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24poly_5fmerge_5fpairs_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24poly_5fmerge_5fpairs_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__poly_merge_pairs.case_0 EoCases.__poly_merge_pairs.case_1

theorem eo__24poly_5fmerge_5fpairs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fmerge_5fpairs.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24poly_5fmerge_5fpairs
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24poly_5fmerge_5fpairs s1 a0) (fun s' t => Represents.rep s' t (__poly_merge_pairs x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fmerge_5fpairs_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fmod_5fcoeffs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mod_coeffs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mod_coeffs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fmod_5fcoeffs
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_mod_coeffs.case_0
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_mod_coeffs.case_0 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_mod_coeffs`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fmod_5fcoeffs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mod_coeffs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mod_coeffs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fmod_5fcoeffs
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mod_coeffs.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fmod_5fcoeffs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fmod_5fcoeffs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mod_coeffs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mod_coeffs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fmod_5fcoeffs
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_mod_coeffs.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_mod_coeffs.case_1
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_mod_coeffs.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__poly_mod_coeffs.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__poly_mod_coeffs.case_1
  store_step with CtorSpec.eo__40_40mon.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a1 h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__poly_mod_coeffs.case_1
  step as ⟨e_v14, he_v14⟩
  store_step with Store.builtin_spec_to_z s2 e_v14 (by rw [he_v14]; rfl) h_v9 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 dropping h_v11 h_v13 he_v14 hinv2 e_v14 s2 v11 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_int_mod s3 e_v15 (by rw [he_v15]; rfl) h_v14 h_a1 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 dropping h_v14 he_v15 hinv3 e_v15 s3 v14
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_u32_spec s4 0#u32 (0) (by rfl) hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 h_v15 dropping hinv4 s4
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_eq s5 e_v17 (by rw [he_v17]; rfl) h_v15 h_v16 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 dropping h_v15 h_v16 he_v17 hinv5 e_v17 s5 v15 v16
  have h_ite_v29 := (show if_0_eo__24poly_5fmod_5fcoeffs s6 v17 v2 a1 v12 v9 ⦃ r s' => s'.Inv ∧ s6.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24poly_5fmod_5fcoeffs
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s6
    rcases Store.boolean_value_term h_v17 with ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩ | ⟨hx_18, hbv_18⟩
    · ite_branch hbv_18
      store_step with ih.eo__24poly_5fmod_5fcoeffs s6 v2 a1 _ _ hinv6 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 dropping h_v17 v17
      ite_done hinv7 hG with (eo_ite_true_rep _ hx_18 h_v18)
    · ite_branch hbv_18
      store_step with CtorSpec.eo__40_40poly.constant s6 hinv6 h64 as ⟨v19, s7, hinv7, h_v19⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 dropping h_v17 v17
      store_step with CtorSpec.eo__40_40mon.constant s7 hinv7 h64 as ⟨v20, s8, hinv8, h_v20⟩ growing hG carrying h_a1 h_v2 h_v9 h_v12 h_v19 dropping
      store_step with Store.apply_rep s8 v20 v12 _ _ hinv8 h64 h_v20 h_v12 (by ns_tac) (by ns_tac) as ⟨v21, s9, hinv9, h_v21⟩ growing hG carrying h_a1 h_v2 h_v9 h_v19 dropping h_v12 h_v20 hinv8 s8 v12 v20
      step as ⟨e_v22, he_v22⟩
      store_step with Store.builtin_spec_to_z s9 e_v22 (by rw [he_v22]; rfl) h_v9 hinv9 h64 as ⟨v22, s10, hinv10, h_v22⟩ growing hG carrying h_a1 h_v2 h_v19 h_v21 dropping h_v9 he_v22 hinv9 e_v22 s9 v9
      step as ⟨e_v23, he_v23⟩
      store_step with Store.builtin_spec_int_mod s10 e_v23 (by rw [he_v23]; rfl) h_v22 h_a1 hinv10 h64 as ⟨v23, s11, hinv11, h_v23⟩ growing hG carrying h_a1 h_v2 h_v19 h_v21 dropping h_v22 he_v23 hinv10 e_v23 s10 v22
      step as ⟨e_v24, he_v24⟩
      store_step with Store.builtin_spec_to_q s11 e_v24 (by rw [he_v24]; rfl) h_v23 hinv11 h64 as ⟨v24, s12, hinv12, h_v24⟩ growing hG carrying h_a1 h_v2 h_v19 h_v21 dropping h_v23 he_v24 hinv11 e_v24 s11 v23
      store_step with Store.apply_mk_rep s12 v21 v24 _ _ hinv12 h64 h_v21 h_v24 as ⟨v25, s13, hinv13, h_v25⟩ growing hG carrying h_a1 h_v2 h_v19 dropping h_v21 h_v24 hinv12 s12 v21 v24
      store_step with Store.apply_mk_rep s13 v19 v25 _ _ hinv13 h64 h_v19 h_v25 as ⟨v26, s14, hinv14, h_v26⟩ growing hG carrying h_a1 h_v2 dropping h_v19 h_v25 hinv13 s13 v19 v25
      store_step with ih.eo__24poly_5fmod_5fcoeffs s14 v2 a1 _ _ hinv14 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v27, s15, hinv15, h_v27⟩ growing hG carrying h_v26 dropping h_a1 h_v2 hinv14 s14 v2
      store_step with Store.apply_mk_rep s15 v26 v27 _ _ hinv15 h64 h_v26 h_v27 as ⟨v28, s16, hinv16, h_v28⟩ growing hG carrying dropping h_v26 h_v27 hinv15 s15 v26 v27
      ite_done hinv16 hG with (eo_ite_false_rep _ hx_18 h_v28)
    · ite_branch hbv_18
      ite_stuck hinv6 hG with hx_18)
  store_step with h_ite_v29 as ⟨v29, s7, hinv7, h_v29⟩ growing hG carrying dropping h_a1 h_ite_v29 h_v12 h_v17 h_v2 h_v9 hinv6 s6 v12 v17 v2 v9
  case_done hinv7 hG with h_v29 in EoCases.__poly_mod_coeffs.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_mod_coeffs`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fmod_5fcoeffs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mod_coeffs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mod_coeffs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fmod_5fcoeffs
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mod_coeffs.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fmod_5fcoeffs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_mod_coeffs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fmod_5fcoeffs.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_mod_coeffs x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_mod_coeffs.case_0 x_a0 x_a1, EoCases.__poly_mod_coeffs.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_mod_coeffs
  unfold EoCases.__poly_mod_coeffs.case_0 EoCases.__poly_mod_coeffs.case_1
  logos_eq

theorem body_eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fmod_5fcoeffs s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_mod_coeffs x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fmod_5fcoeffs.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fmod_5fcoeffs
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fmod_5fcoeffs_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24poly_5fmod_5fcoeffs_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__poly_mod_coeffs.case_0 EoCases.__poly_mod_coeffs.case_1

theorem eo__24poly_5fmod_5fcoeffs_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fmod_5fcoeffs.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fmod_5fcoeffs
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 985#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24poly_5fmod_5fcoeffs s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_mod_coeffs x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_985 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_985 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fmod_5fcoeffs_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fmul
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_mul.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_mul.case_0
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_mul.case_0
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__poly_mul.case_0
  store_step with ih.eo__24poly_5fmul_5fmon_5fruns s2 v5 a0 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_a0 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a0 h_v2 h_v5 h_v7 hinv2 s2 v2 v5 v7
  store_step with ih.eo__24poly_5fsum s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v8 hinv3 s3 v8
  case_done hinv4 hG with h_v9 in EoCases.__poly_mul.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_mul`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fmul
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mul.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fmul_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fmul
  have hG := Store.Grows.refl s
  store_step with ih.eo__24poly_5fmul_5flist s a0 a1 _ _ hinv h64 hrem h_a0 h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  store_step with ih.eo__24poly_5fsum s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_mul.case_1 using hn_a0 hn_a1

/-- logos's `__poly_mul` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fmul.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_mul x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_mul.case_0 x_a0 x_a1, EoCases.__poly_mul.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_mul
  unfold EoCases.__poly_mul.case_0 EoCases.__poly_mul.case_1
  logos_eq

theorem body_eo__24poly_5fmul_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fmul s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_mul x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fmul.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fmul
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fmul_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24poly_5fmul_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__poly_mul.case_0 EoCases.__poly_mul.case_1

theorem eo__24poly_5fmul_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fmul.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fmul
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24poly_5fmul s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_mul x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fmul_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fmul_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fmul_5flist s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_list.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_list.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fmul_5flist
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_mul_list.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_mul_list.case_0
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_mul_list.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24poly_5fmul_5fmon_5fruns s2 v5 a1 _ _ hinv2 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24poly_5fsum s3 v8 _ hinv3 h64 (hG.rem hrem) h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v8 hinv3 s3 v8
  store_step with Store.apply_mk_rep s4 v7 v9 _ _ hinv4 h64 h_v7 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 dropping h_v7 h_v9 hinv4 s4 v7 v9
  store_step with ih.eo__24poly_5fmul_5flist s5 v2 a1 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v10 dropping h_a1 h_v2 hinv5 s5 v2
  store_step with Store.apply_mk_rep s6 v10 v11 _ _ hinv6 h64 h_v10 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v10 h_v11 hinv6 s6 v10 v11
  case_done hinv7 hG with h_v12 in EoCases.__poly_mul_list.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_mul_list`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fmul_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fmul_5flist s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_list.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_list.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fmul_5flist
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mul_list.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fmul_5flist_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fmul_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fmul_5flist s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_list.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_list.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fmul_5flist
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_mul_list.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_mul_list.case_1 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_mul_list`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fmul_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fmul_5flist s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_list.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_list.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fmul_5flist
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mul_list.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fmul_5flist_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_mul_list` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fmul_5flist.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_mul_list x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_mul_list.case_0 x_a0 x_a1, EoCases.__poly_mul_list.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_mul_list
  unfold EoCases.__poly_mul_list.case_0 EoCases.__poly_mul_list.case_1
  logos_eq

theorem body_eo__24poly_5fmul_5flist_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fmul_5flist s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_mul_list x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fmul_5flist.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fmul_5flist
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fmul_5flist_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24poly_5fmul_5flist_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__poly_mul_list.case_0 EoCases.__poly_mul_list.case_1

theorem eo__24poly_5fmul_5flist_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fmul_5flist.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fmul_5flist
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 987#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24poly_5fmul_5flist s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_mul_list x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_987 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_987 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fmul_5flist_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fmul_5fmon_5fruns s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_mon_runs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_mon_runs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fmul_5fmon_5fruns
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_mul_mon_runs.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_mul_mon_runs.case_0 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_mul_mon_runs`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fmul_5fmon_5fruns s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_mon_runs.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_mon_runs.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fmul_5fmon_5fruns
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mul_mon_runs.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fmul_5fmon_5fruns_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fmul_5fmon_5fruns s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_mon_runs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_mon_runs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fmul_5fmon_5fruns
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_mul_mon_runs.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_mul_mon_runs.case_1
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_mul_mon_runs.case_1
  store_step with ih.eo__24mon_5fmul_5fmon s1 a0 v5 _ _ hinv1 h64 (hG.rem hrem) h_a0 h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24poly_5fmul_5fmon_5fruns s2 a0 v2 _ _ hinv2 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_a0 h_v2 hinv2 s2 v2
  store_step with ih.eo__24poly_5fruns_5fcons s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__poly_mul_mon_runs.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_mul_mon_runs`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fmul_5fmon_5fruns s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_mul_mon_runs.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_mul_mon_runs.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fmul_5fmon_5fruns
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_mul_mon_runs.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fmul_5fmon_5fruns_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_mul_mon_runs` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fmul_5fmon_5fruns.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_mul_mon_runs x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_mul_mon_runs.case_0 x_a0 x_a1, EoCases.__poly_mul_mon_runs.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_mul_mon_runs
  unfold EoCases.__poly_mul_mon_runs.case_0 EoCases.__poly_mul_mon_runs.case_1
  logos_eq

theorem body_eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fmul_5fmon_5fruns s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_mul_mon_runs x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fmul_5fmon_5fruns.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fmul_5fmon_5fruns
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fmul_5fmon_5fruns_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24poly_5fmul_5fmon_5fruns_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__poly_mul_mon_runs.case_0 EoCases.__poly_mul_mon_runs.case_1

theorem eo__24poly_5fmul_5fmon_5fruns_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fmul_5fmon_5fruns.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fmul_5fmon_5fruns
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 988#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24poly_5fmul_5fmon_5fruns s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_mul_mon_runs x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_988 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_988 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fmul_5fmon_5fruns_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_neg.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_neg.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fneg
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_neg.case_0
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_neg.case_0 using hn_a0

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_neg`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_neg.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_neg.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fneg
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__40_40poly_2ezero as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp._at__at_poly_zero) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_neg.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fneg_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24poly_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_neg.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_neg.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fneg
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_neg.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_neg.case_1
  store_step with CtorSpec.eo__40_40poly.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_neg.case_1
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__poly_neg.case_1
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__poly_neg.case_1
  store_step with CtorSpec.eo__40_40mon.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v9 h_v11 h_v12 dropping h_v4 h_v5 h_v6 h_v8 hinv1 s1 v4 v5 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__poly_neg.case_1
  store_step with CtorSpec.eo__40_40poly.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with CtorSpec.eo__40_40mon.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping hinv3 s3
  store_step with Store.apply_rep s4 v15 v12 _ _ hinv4 h64 h_v15 h_v12 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v14 dropping h_v12 h_v15 hinv4 s4 v12 v15
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_neg s5 e_v17 (by rw [he_v17]; rfl) h_v9 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v2 h_v14 h_v16 dropping h_v9 he_v17 hinv5 e_v17 s5 v9
  store_step with Store.apply_mk_rep s6 v16 v17 _ _ hinv6 h64 h_v16 h_v17 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v2 h_v14 dropping h_v16 h_v17 hinv6 s6 v16 v17
  store_step with Store.apply_mk_rep s7 v14 v18 _ _ hinv7 h64 h_v14 h_v18 as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v2 dropping h_v14 h_v18 hinv7 s7 v14 v18
  store_step with ih.eo__24poly_5fneg s8 v2 _ hinv8 h64 (hG.rem hrem) h_v2 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v19 dropping h_v2 hinv8 s8 v2
  store_step with Store.apply_mk_rep s9 v19 v20 _ _ hinv9 h64 h_v19 h_v20 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying dropping h_v19 h_v20 hinv9 s9 v19 v20
  case_done hinv10 hG with h_v21 in EoCases.__poly_neg.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_neg`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_neg.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_neg.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fneg
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40poly as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_poly) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_neg.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fneg_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

/-- logos's `__poly_neg` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fneg.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __poly_neg x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_neg.case_0 x_a0, EoCases.__poly_neg.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __poly_neg
  unfold EoCases.__poly_neg.case_0 EoCases.__poly_neg.case_1
  logos_eq

theorem body_eo__24poly_5fneg_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24poly_5fneg s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_neg x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fneg.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24poly_5fneg
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24poly_5fneg_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24poly_5fneg_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__poly_neg.case_0 EoCases.__poly_neg.case_1

theorem eo__24poly_5fneg_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fneg.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24poly_5fneg
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 989#u32 _ [a0] rfl
    (fun s1 => body_eo__24poly_5fneg s1 a0) (fun s' t => Represents.rep s' t (__poly_neg x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_989 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_989 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fneg_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fruns_5fcons s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_runs_cons.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_runs_cons.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fruns_5fcons
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_runs_cons.case_0
  store_step with CtorSpec.eo__40_40mon.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__poly_runs_cons.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v15 as ⟨v18, v19, x_v18, x_v19, h_v18, h_v19, hn_v18, hn_v19⟩ using hinv2 else hinv2 hG in EoCases.__poly_runs_cons.case_0
  store_step with CtorSpec.eo__40_40poly.constant s2 hinv2 h64 as ⟨v20, s3, hinv3, h_v20⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v18 h_v19 dropping h_v11 h_v12 h_v13 h_v15 hinv2 s2 v11 v12 v13 v15
  pat_same v18 v20 with h_v18 h_v20 using hinv3 else hinv3 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v19 as ⟨v22, v23, x_v22, x_v23, h_v22, h_v23, hn_v22, hn_v23⟩ using hinv3 else hinv3 hG in EoCases.__poly_runs_cons.case_0
  pat_unapply h_v22 as ⟨v25, v26, x_v25, x_v26, h_v25, h_v26, hn_v25, hn_v26⟩ using hinv3 else hinv3 hG in EoCases.__poly_runs_cons.case_0
  store_step with CtorSpec.eo__40_40mon.constant s3 hinv3 h64 as ⟨v27, s4, hinv4, h_v27⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v25 h_v26 dropping h_v18 h_v19 h_v20 h_v22 hinv3 s3 v18 v19 v20 v22
  pat_same v25 v27 with h_v25 h_v27 using hinv4 else hinv4 hG in EoCases.__poly_runs_cons.case_0
  step as ⟨e_v28, he_v28⟩
  store_step with Store.builtin_spec_cmp s4 e_v28 (by rw [he_v28]; rfl) h_v26 h_v5 hinv4 h64 as ⟨v28, s5, hinv5, h_v28⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 dropping h_v25 h_v27 he_v28 hinv4 e_v28 s4 v25 v27
  have h_ite_v63 := (show if_2_eo__24poly_5fruns_5fcons s5 v28 v5 v2 v26 v23 v16 v9 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_2_eo__24poly_5fruns_5fcons
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    rcases Store.boolean_value_term h_v28 with ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩ | ⟨hx_29, hbv_29⟩
    · ite_branch hbv_29
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v29, s6, hinv6, h_v29⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 dropping h_v28 v28
      store_step with CtorSpec.eo__40_40poly.constant s6 hinv6 h64 as ⟨v30, s7, hinv7, h_v30⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 dropping
      store_step with CtorSpec.eo__40_40mon.constant s7 hinv7 h64 as ⟨v31, s8, hinv8, h_v31⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v30 dropping
      store_step with Store.apply_rep s8 v31 v5 _ _ hinv8 h64 h_v31 h_v5 (by ns_tac) (by ns_tac) as ⟨v32, s9, hinv9, h_v32⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v30 dropping h_v31 v31
      store_step with Store.apply_rep s9 v32 v2 _ _ hinv9 h64 h_v32 h_v2 (by ns_tac) (by ns_tac) as ⟨v33, s10, hinv10, h_v33⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v30 dropping h_v32 v32
      store_step with Store.apply_rep s10 v30 v33 _ _ hinv10 h64 h_v30 h_v33 (by ns_tac) (by ns_tac) as ⟨v34, s11, hinv11, h_v34⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 dropping h_v30 h_v33 v30 v33
      store_step with CtorSpec.eo__40_40poly.constant s11 hinv11 h64 as ⟨v35, s12, hinv12, h_v35⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 dropping
      store_step with CtorSpec.eo__40_40mon.constant s12 hinv12 h64 as ⟨v36, s13, hinv13, h_v36⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 h_v35 dropping
      store_step with Store.apply_rep s13 v36 v26 _ _ hinv13 h64 h_v36 h_v26 (by ns_tac) (by ns_tac) as ⟨v37, s14, hinv14, h_v37⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 h_v35 dropping h_v36 v36
      store_step with Store.apply_rep s14 v37 v23 _ _ hinv14 h64 h_v37 h_v23 (by ns_tac) (by ns_tac) as ⟨v38, s15, hinv15, h_v38⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 h_v35 dropping h_v37 v37
      store_step with Store.apply_rep s15 v35 v38 _ _ hinv15 h64 h_v35 h_v38 (by ns_tac) (by ns_tac) as ⟨v39, s16, hinv16, h_v39⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 dropping h_v35 h_v38 v35 v38
      store_step with Store.apply_rep s16 v39 v16 _ _ hinv16 h64 h_v39 h_v16 (by ns_tac) (by ns_tac) as ⟨v40, s17, hinv17, h_v40⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 h_v34 dropping h_v39 v39
      store_step with Store.apply_rep s17 v34 v40 _ _ hinv17 h64 h_v34 h_v40 (by ns_tac) (by ns_tac) as ⟨v41, s18, hinv18, h_v41⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v29 dropping h_v34 h_v40 v34 v40
      store_step with Store.apply_rep s18 v29 v41 _ _ hinv18 h64 h_v29 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s19, hinv19, h_v42⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 dropping h_v29 h_v41 v29 v41
      store_step with Store.apply_rep s19 v42 v9 _ _ hinv19 h64 h_v42 h_v9 (by ns_tac) (by ns_tac) as ⟨v43, s20, hinv20, h_v43⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 dropping h_v42 v42
      ite_done hinv20 hG with (eo_ite_true_rep _ hx_29 h_v43)
    · ite_branch hbv_29
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s5 hinv5 h64 as ⟨v44, s6, hinv6, h_v44⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 dropping h_v28 v28
      store_step with CtorSpec.eo__40_40poly.constant s6 hinv6 h64 as ⟨v45, s7, hinv7, h_v45⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v44 dropping
      store_step with CtorSpec.eo__40_40mon.constant s7 hinv7 h64 as ⟨v46, s8, hinv8, h_v46⟩ growing hG carrying h_v2 h_v5 h_v9 h_v16 h_v23 h_v26 h_v44 h_v45 dropping hinv7 s7
      store_step with Store.apply_rep s8 v46 v5 _ _ hinv8 h64 h_v46 h_v5 (by ns_tac) (by ns_tac) as ⟨v47, s9, hinv9, h_v47⟩ growing hG carrying h_v2 h_v9 h_v16 h_v23 h_v26 h_v44 h_v45 dropping h_v46 h_v5 hinv8 s8 v46 v5
      store_step with Store.apply_rep s9 v47 v2 _ _ hinv9 h64 h_v47 h_v2 (by ns_tac) (by ns_tac) as ⟨v48, s10, hinv10, h_v48⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v44 h_v45 dropping h_v2 h_v47 hinv9 s9 v2 v47
      store_step with Store.apply_rep s10 v45 v48 _ _ hinv10 h64 h_v45 h_v48 (by ns_tac) (by ns_tac) as ⟨v49, s11, hinv11, h_v49⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v44 dropping h_v45 h_v48 hinv10 s10 v45 v48
      store_step with CtorSpec.eo__40_40poly_2ezero.constant s11 hinv11 h64 as ⟨v50, s12, hinv12, h_v50⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v44 h_v49 dropping hinv11 s11
      store_step with Store.apply_rep s12 v49 v50 _ _ hinv12 h64 h_v49 h_v50 (by ns_tac) (by ns_tac) as ⟨v51, s13, hinv13, h_v51⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v44 dropping h_v49 h_v50 hinv12 s12 v49 v50
      store_step with Store.apply_rep s13 v44 v51 _ _ hinv13 h64 h_v44 h_v51 (by ns_tac) (by ns_tac) as ⟨v52, s14, hinv14, h_v52⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 dropping h_v44 h_v51 hinv13 s13 v44 v51
      store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s14 hinv14 h64 as ⟨v53, s15, hinv15, h_v53⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v52 dropping hinv14 s14
      store_step with CtorSpec.eo__40_40poly.constant s15 hinv15 h64 as ⟨v54, s16, hinv16, h_v54⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v52 h_v53 dropping hinv15 s15
      store_step with CtorSpec.eo__40_40mon.constant s16 hinv16 h64 as ⟨v55, s17, hinv17, h_v55⟩ growing hG carrying h_v9 h_v16 h_v23 h_v26 h_v52 h_v53 h_v54 dropping hinv16 s16
      store_step with Store.apply_rep s17 v55 v26 _ _ hinv17 h64 h_v55 h_v26 (by ns_tac) (by ns_tac) as ⟨v56, s18, hinv18, h_v56⟩ growing hG carrying h_v9 h_v16 h_v23 h_v52 h_v53 h_v54 dropping h_v26 h_v55 hinv17 s17 v26 v55
      store_step with Store.apply_rep s18 v56 v23 _ _ hinv18 h64 h_v56 h_v23 (by ns_tac) (by ns_tac) as ⟨v57, s19, hinv19, h_v57⟩ growing hG carrying h_v9 h_v16 h_v52 h_v53 h_v54 dropping h_v23 h_v56 hinv18 s18 v23 v56
      store_step with Store.apply_rep s19 v54 v57 _ _ hinv19 h64 h_v54 h_v57 (by ns_tac) (by ns_tac) as ⟨v58, s20, hinv20, h_v58⟩ growing hG carrying h_v9 h_v16 h_v52 h_v53 dropping h_v54 h_v57 hinv19 s19 v54 v57
      store_step with Store.apply_rep s20 v58 v16 _ _ hinv20 h64 h_v58 h_v16 (by ns_tac) (by ns_tac) as ⟨v59, s21, hinv21, h_v59⟩ growing hG carrying h_v9 h_v52 h_v53 dropping h_v16 h_v58 hinv20 s20 v16 v58
      store_step with Store.apply_rep s21 v53 v59 _ _ hinv21 h64 h_v53 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s22, hinv22, h_v60⟩ growing hG carrying h_v9 h_v52 dropping h_v53 h_v59 hinv21 s21 v53 v59
      store_step with Store.apply_rep s22 v60 v9 _ _ hinv22 h64 h_v60 h_v9 (by ns_tac) (by ns_tac) as ⟨v61, s23, hinv23, h_v61⟩ growing hG carrying h_v52 dropping h_v60 h_v9 hinv22 s22 v60 v9
      store_step with Store.apply_rep s23 v52 v61 _ _ hinv23 h64 h_v52 h_v61 (by ns_tac) (by ns_tac) as ⟨v62, s24, hinv24, h_v62⟩ growing hG carrying dropping h_v52 h_v61 hinv23 s23 v52 v61
      ite_done hinv24 hG with (eo_ite_false_rep _ hx_29 h_v62)
    · ite_branch hbv_29
      ite_stuck hinv5 hG with hx_29)
  store_step with h_ite_v63 as ⟨v63, s6, hinv6, h_v63⟩ growing hG carrying dropping h_ite_v63 h_v16 h_v2 h_v23 h_v26 h_v28 h_v5 h_v9 hinv5 s5 v16 v2 v23 v26 v28 v5 v9
  case_done hinv6 hG with h_v63 in EoCases.__poly_runs_cons.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12 hn_v15 hn_v16 hn_v18 hn_v19 hn_v22 hn_v23 hn_v25 hn_v26

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_runs_cons`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fruns_5fcons s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_runs_cons.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_runs_cons.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fruns_5fcons
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40mon as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_mon) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_runs_cons.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fruns_5fcons_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fruns_5fcons s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_runs_cons.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_runs_cons.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fruns_5fcons
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_runs_cons.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_runs_cons.case_1
  store_step with CtorSpec.eo__40_40mon.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_runs_cons.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo__40_40poly.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with CtorSpec.eo__40_40mon.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 h_v7 h_v8 dropping h_v5 h_v9 hinv4 s4 v5 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v7 h_v8 dropping h_v10 h_v2 hinv5 s5 v10 v2
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_v7 dropping h_v11 h_v8 hinv6 s6 v11 v8
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_v7 h_v12 dropping hinv7 s7
  store_step with Store.apply_rep s8 v12 v13 _ _ hinv8 h64 h_v12 h_v13 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_v7 dropping h_v12 h_v13 hinv8 s8 v12 v13
  store_step with Store.apply_rep s9 v7 v14 _ _ hinv9 h64 h_v7 h_v14 (by ns_tac) (by ns_tac) as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 dropping h_v14 h_v7 hinv9 s9 v14 v7
  store_step with Store.apply_rep s10 v15 a1 _ _ hinv10 h64 h_v15 h_a1 (by ns_tac) (by ns_tac) as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying dropping h_a1 h_v15 hinv10 s10 v15
  case_done hinv11 hG with h_v16 in EoCases.__poly_runs_cons.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_runs_cons`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fruns_5fcons s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_runs_cons.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_runs_cons.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fruns_5fcons
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__40_40mon as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp._at__at_mon) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_runs_cons.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fruns_5fcons_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_runs_cons` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fruns_5fcons.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_runs_cons x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_runs_cons.case_0 x_a0 x_a1, EoCases.__poly_runs_cons.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_runs_cons
  unfold EoCases.__poly_runs_cons.case_0 EoCases.__poly_runs_cons.case_1
  logos_eq

theorem body_eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fruns_5fcons s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_runs_cons x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fruns_5fcons.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24poly_5fruns_5fcons
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24poly_5fruns_5fcons_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24poly_5fruns_5fcons_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__poly_runs_cons.case_0 EoCases.__poly_runs_cons.case_1

theorem eo__24poly_5fruns_5fcons_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fruns_5fcons.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fruns_5fcons
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24poly_5fruns_5fcons s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_runs_cons x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fruns_5fcons_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fsum_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fsum s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__poly_sum.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__poly_sum.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fsum
  have hG := Store.Grows.refl s
  store_step with ih.eo__24poly_5fsum_5frec s a0 a0 _ _ hinv h64 hrem h_a0 h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  case_done hinv1 hG with h_v0 in EoCases.__poly_sum.case_0 using hn_a0

/-- logos's `__poly_sum` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fsum.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __poly_sum x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_sum.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __poly_sum
  unfold EoCases.__poly_sum.case_0
  logos_eq

theorem body_eo__24poly_5fsum_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24poly_5fsum s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_sum x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fsum.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24poly_5fsum
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24poly_5fsum_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__poly_sum.case_0

theorem eo__24poly_5fsum_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fsum.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24poly_5fsum
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24poly_5fsum s1 a0) (fun s' t => Represents.rep s' t (__poly_sum x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fsum_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24poly_5fsum_5frec
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping
  pat_same a1 v0 with h_a1 h_v0 using hinv1 else hinv1 hG in EoCases.__poly_sum_rec.case_0
  store_step with CtorSpec.eo__40_40poly_2ezero.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__poly_sum_rec.case_0 using hn_a0 hn_a1

set_option linter.internalConstructors false in
/-- Case 0 of `$poly_sum_rec`, called behind the test of its first pattern. -/
theorem try_0_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24poly_5fsum_5frec
  step with Store.head_is_spec s a1 0#u32 schema.Constructor.eo__24eo_5fList_5fnil as ⟨b, hf⟩
  cases b
  · have hne : x_a1 ≠ (Eo.Term.__eo_List_nil) := by
      intro he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_sum_rec.case_0
  · simp only [ite_true]
    exact case_0_eo__24poly_5fsum_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24poly_5fsum_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_sum_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_sum_rec.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_sum_rec.case_1
  store_step with CtorSpec.eo__24eo_5fList_5fnil.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v2 v7 with h_v2 h_v7 using hinv2 else hinv2 hG in EoCases.__poly_sum_rec.case_1
  case_done hinv2 hG with h_v5 in EoCases.__poly_sum_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 1 of `$poly_sum_rec`, called behind the test of its first pattern. -/
theorem try_1_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24poly_5fsum_5frec
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_sum_rec.case_1
  · simp only [ite_true]
    exact case_1_eo__24poly_5fsum_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24poly_5fsum_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__poly_sum_rec.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__poly_sum_rec.case_2
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 dropping h_a0 h_v1 h_v5 v1 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__poly_sum_rec.case_2
  store_step with ih.eo__24poly_5fmerge_5fpairs s1 a1 _ hinv1 h64 (hG.rem hrem) h_a1 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_a1 h_v4 h_v6 hinv1 s1 v4 v6
  case_again hinv2 hG with h_v2 h_v7 in EoCases.__poly_sum_rec.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

set_option linter.internalConstructors false in
/-- Case 2 of `$poly_sum_rec`, called behind the test of its first pattern. -/
theorem try_2_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = some (__poly_sum_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__poly_sum_rec.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24poly_5fsum_5frec
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo__24eo_5fList_5fcons as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.__eo_List_cons) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__poly_sum_rec.case_2
  · simp only [ite_true]
    exact case_2_eo__24poly_5fsum_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__poly_sum_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24poly_5fsum_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __poly_sum_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__poly_sum_rec.case_0 x_a0 x_a1, EoCases.__poly_sum_rec.case_1 x_a0 x_a1, EoCases.__poly_sum_rec.case_2 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __poly_sum_rec
  unfold EoCases.__poly_sum_rec.case_0 EoCases.__poly_sum_rec.case_1 EoCases.__poly_sum_rec.case_2
  logos_eq

theorem step_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__poly_sum_rec x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __poly_sum_rec x_a0 x_a1 = __poly_sum_rec y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24poly_5fsum_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24poly_5fsum_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with try_0_eo__24poly_5fsum_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with try_1_eo__24poly_5fsum_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_step with try_2_eo__24poly_5fsum_5frec_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hn_a1 hc0 hc1 hc2 in EoCases.__poly_sum_rec.case_0 EoCases.__poly_sum_rec.case_1 EoCases.__poly_sum_rec.case_2

theorem body_eo__24poly_5fsum_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_sum_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24poly_5fsum_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__poly_sum_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24poly_5fsum_5frec body_eo__24poly_5fsum_5frec_loop
  step with step_eo__24poly_5fsum_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24poly_5fsum_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24poly_5fsum_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24poly_5fsum_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24poly_5fsum_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 992#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24poly_5fsum_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__poly_sum_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_992 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_992 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24poly_5fsum_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_ac_merge.case_0
    store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_ac_merge.case_0
    case_done hinv2 hG with h_a2 in EoCases.__re_ac_merge.case_0 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_ac_merge.case_0
    store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_a2 dropping h_a0 h_v0 hinv1 s1 v0
    pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_ac_merge.case_0
    case_done hinv2 hG with h_a2 in EoCases.__re_ac_merge.case_0 using hn_a0 hn_a1 hn_a2

/-- Case 0 of `$re_ac_merge`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5fac_5fmerge
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_union) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_ac_merge.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5fac_5fmerge_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2

theorem case_1_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
    pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_ac_merge.case_1
    store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping
    pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_ac_merge.case_1
    store_step with CtorSpec.eo_re_2enone.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 h_v1 dropping
    case_done hinv3 hG with h_v2 in EoCases.__re_ac_merge.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
    pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_ac_merge.case_1
    store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
    pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_ac_merge.case_1
    store_step with CtorSpec.eo_re_2enone.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
    case_done hinv3 hG with h_v2 in EoCases.__re_ac_merge.case_1 using hn_a0 hn_a1 hn_a2

/-- Case 1 of `$re_ac_merge`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5fac_5fmerge
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_inter) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_ac_merge.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5fac_5fmerge_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2

theorem case_2_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__re_ac_merge.case_2
    case_done hinv hG with h_a1 in EoCases.__re_ac_merge.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__re_ac_merge.case_2
    case_done hinv hG with h_a1 in EoCases.__re_ac_merge.case_2 using hn_a0 hn_a1 hn_a2

theorem case_3_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_3_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_3 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_3 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_a2 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_same v10 a0 with h_v10 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 dropping
    store_step with Store.apply_rep s1 v12 v2 _ _ hinv1 h64 h_v12 h_v2 (by ns_tac) (by ns_tac) as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 dropping
    store_step with Store.apply_rep s2 a0 v11 _ _ hinv2 h64 h_a0 h_v11 (by ns_tac) (by ns_tac) as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 dropping
    store_step with Store.apply_rep s3 v14 v8 _ _ hinv3 h64 h_v14 h_v8 (by ns_tac) (by ns_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 h_v14 dropping
    step as ⟨e_v16, he_v16⟩
    store_step with Store.builtin_spec_list_diff n ih.eo__24eo_5fis_5flist_5fnil s4 e_v16 (by rw [he_v16]; rfl) h_a0 h_v13 h_v15 hinv4 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 dropping
    store_step with Store.apply_rep s5 a0 v11 _ _ hinv5 h64 h_a0 h_v11 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v16 dropping
    store_step with Store.apply_rep s6 v17 v8 _ _ hinv6 h64 h_v17 h_v8 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v16 h_v17 dropping
    step as ⟨e_v19, he_v19⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s7 e_v19 (by rw [he_v19]; rfl) h_a0 h_v16 h_v18 hinv7 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v7 h_v8 h_v10 h_v11 h_v12 h_v13 h_v14 h_v15 h_v16 h_v17 h_v18 dropping
    case_done hinv8 hG with h_v19 in EoCases.__re_ac_merge.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11
  · skip
    pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_a2 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_unapply h_v7 as ⟨v10, v11, x_v10, x_v11, h_v10, h_v11, hn_v10, hn_v11⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    pat_same v10 a0 with h_v10 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_3
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v12, s1, hinv1, h_v12⟩ growing hG carrying h_a0 h_v2 h_v8 h_v11 dropping h_a1 h_a2 h_v1 h_v10 h_v4 h_v5 h_v7 v1 v10 v4 v5 v7
    store_step with Store.apply_rep s1 v12 v2 _ _ hinv1 h64 h_v12 h_v2 (by ns_tac) (by ns_tac) as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_a0 h_v8 h_v11 dropping h_v12 h_v2 hinv1 s1 v12 v2
    store_step with Store.apply_rep s2 a0 v11 _ _ hinv2 h64 h_a0 h_v11 (by ns_tac) (by ns_tac) as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_a0 h_v8 h_v11 h_v13 dropping hinv2 s2
    store_step with Store.apply_rep s3 v14 v8 _ _ hinv3 h64 h_v14 h_v8 (by ns_tac) (by ns_tac) as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_a0 h_v8 h_v11 h_v13 dropping h_v14 hinv3 s3 v14
    step as ⟨e_v16, he_v16⟩
    store_step with Store.builtin_spec_list_diff n ih.eo__24eo_5fis_5flist_5fnil s4 e_v16 (by rw [he_v16]; rfl) h_a0 h_v13 h_v15 hinv4 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_v8 h_v11 dropping h_v13 h_v15 he_v16 hinv4 e_v16 s4 v13 v15
    store_step with Store.apply_rep s5 a0 v11 _ _ hinv5 h64 h_a0 h_v11 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_a0 h_v8 h_v16 dropping h_v11 hinv5 s5 v11
    store_step with Store.apply_rep s6 v17 v8 _ _ hinv6 h64 h_v17 h_v8 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_a0 h_v16 dropping h_v17 h_v8 hinv6 s6 v17 v8
    step as ⟨e_v19, he_v19⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s7 e_v19 (by rw [he_v19]; rfl) h_a0 h_v16 h_v18 hinv7 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying dropping h_a0 h_v16 h_v18 he_v19 hinv7 e_v19 s7 v16 v18
    case_done hinv8 hG with h_v19 in EoCases.__re_ac_merge.case_3 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5 hn_v7 hn_v8 hn_v10 hn_v11

theorem case_4_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_4_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_4 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_4 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v7 h_a2 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    have h_ite_v16 := (show if_1_eo__24re_5fac_5fmerge s4 v9 a0 a2 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_1_eo__24re_5fac_5fmerge
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 a2 _ _ hinv4 h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
        store_step with Store.apply_rep s5 a0 v5 _ _ hinv5 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
        store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
        store_step with Store.apply_rep s7 v10 v12 _ _ hinv7 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
        ite_done hinv8 hG with (eo_ite_true_rep _ hx_10 h_v13)
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 v5 _ _ hinv4 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
        store_step with Store.apply_rep s5 v14 v2 _ _ hinv5 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v14 dropping
        ite_done hinv6 hG with (eo_ite_false_rep _ hx_10 h_v15)
      · ite_branch hbv_10
        ite_stuck hinv4 hG with hx_10)
    store_step with h_ite_v16 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    case_done hinv5 hG with h_v16 in EoCases.__re_ac_merge.case_4 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_4
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_a1 h_v1 h_v4 v1 v4
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v6 hinv1 s1 v6
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v7 h_a2 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a2 h_v2 h_v5 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
    have h_ite_v16 := (show if_1_eo__24re_5fac_5fmerge s4 v9 a0 a2 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_1_eo__24re_5fac_5fmerge
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 a2 _ _ hinv4 h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a2 h_v9 v9
        store_step with Store.apply_rep s5 a0 v5 _ _ hinv5 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v10 dropping
        store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v2 h_v5 h_v10 dropping h_v11 v11
        store_step with Store.apply_rep s7 v10 v12 _ _ hinv7 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v10 h_v12 hinv7 s7 v10 v12
        ite_done hinv8 hG with (eo_ite_true_rep _ hx_10 h_v13)
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 v5 _ _ hinv4 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v2 dropping h_a0 h_a2 h_v5 h_v9 v5 v9
        store_step with Store.apply_rep s5 v14 v2 _ _ hinv5 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_v14 h_v2 v14 v2
        ite_done hinv6 hG with (eo_ite_false_rep _ hx_10 h_v15)
      · ite_branch hbv_10
        ite_stuck hinv4 hG with hx_10)
    store_step with h_ite_v16 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying dropping h_a0 h_a2 h_ite_v16 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
    case_done hinv5 hG with h_v16 in EoCases.__re_ac_merge.case_4 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_5_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_5_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v7 h_a1 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    have h_ite_v16 := (show if_2_eo__24re_5fac_5fmerge s4 v9 a0 a1 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_2_eo__24re_5fac_5fmerge
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 a1 _ _ hinv4 h64 h_a0 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
        store_step with Store.apply_rep s5 a0 v5 _ _ hinv5 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
        store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
        store_step with Store.apply_rep s7 v10 v12 _ _ hinv7 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
        ite_done hinv8 hG with (eo_ite_true_rep _ hx_10 h_v13)
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 v5 _ _ hinv4 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
        store_step with Store.apply_rep s5 v14 v2 _ _ hinv5 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v14 dropping
        ite_done hinv6 hG with (eo_ite_false_rep _ hx_10 h_v15)
      · ite_branch hbv_10
        ite_stuck hinv4 hG with hx_10)
    store_step with h_ite_v16 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    case_done hinv5 hG with h_v16 in EoCases.__re_ac_merge.case_5 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__re_ac_merge.case_5
    store_step with Store.apply_rep s a0 v5 _ _ hinv h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 h_v5 dropping h_a2 h_v1 h_v4 v1 v4
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_v2 h_v5 dropping h_v6 hinv1 s1 v6
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v7 h_a1 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_v2 h_v5 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
    have h_ite_v16 := (show if_2_eo__24re_5fac_5fmerge s4 v9 a0 a1 v5 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_2_eo__24re_5fac_5fmerge
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s4
      rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 a1 _ _ hinv4 h64 h_a0 h_a1 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_a1 h_v9 v9
        store_step with Store.apply_rep s5 a0 v5 _ _ hinv5 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v2 h_v5 h_v10 dropping
        store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v2 h_v5 h_v10 dropping h_v11 v11
        store_step with Store.apply_rep s7 v10 v12 _ _ hinv7 h64 h_v10 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v10 h_v12 hinv7 s7 v10 v12
        ite_done hinv8 hG with (eo_ite_true_rep _ hx_10 h_v13)
      · ite_branch hbv_10
        store_step with Store.apply_rep s4 a0 v5 _ _ hinv4 h64 h_a0 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s5, hinv5, h_v14⟩ growing hG carrying h_v2 dropping h_a0 h_a1 h_v5 h_v9 v5 v9
        store_step with Store.apply_rep s5 v14 v2 _ _ hinv5 h64 h_v14 h_v2 (by ns_tac) (by ns_tac) as ⟨v15, s6, hinv6, h_v15⟩ growing hG carrying dropping h_v14 h_v2 v14 v2
        ite_done hinv6 hG with (eo_ite_false_rep _ hx_10 h_v15)
      · ite_branch hbv_10
        ite_stuck hinv4 hG with hx_10)
    store_step with h_ite_v16 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v16 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
    case_done hinv5 hG with h_v16 in EoCases.__re_ac_merge.case_5 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_6_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_6_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl
  · skip
    store_step with Store.apply_rep s a0 a1 _ _ hinv h64 h_a0 h_a1 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 a0 a2 _ _ hinv1 h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 dropping
    store_step with ih.eo__24eo_5fnil s3 a0 v2 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 dropping
    store_step with Store.apply_mk_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v3 dropping
    store_step with Store.apply_mk_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 h_v1 h_v2 h_v3 h_v4 dropping
    case_done hinv6 hG with h_v5 in EoCases.__re_ac_merge.case_6 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a1 _ _ hinv h64 h_a0 h_a1 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a2 dropping h_a1
    store_step with Store.apply_rep s1 a0 a2 _ _ hinv1 h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_v0 dropping h_a2 hinv1 s1
    store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v0 h_v1 dropping hinv2 s2
    store_step with ih.eo__24eo_5fnil s3 a0 v2 _ _ hinv3 h64 (hG.rem hrem) h_a0 h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 h_v1 dropping h_a0 h_v2 hinv3 s3 v2
    store_step with Store.apply_mk_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v0 dropping h_v1 h_v3 hinv4 s4 v1 v3
    store_step with Store.apply_mk_rep s5 v0 v4 _ _ hinv5 h64 h_v0 h_v4 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying dropping h_v0 h_v4 hinv5 s5 v0 v4
    case_done hinv6 hG with h_v5 in EoCases.__re_ac_merge.case_6 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__re_ac_merge`, each the program's cases from its first on. -/
theorem eo__24re_5fac_5fmerge.helper_4 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_4___re_ac_merge x_a0 x_a1 x_a2 =
      firstSome [EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_4___re_ac_merge
  unfold EoCases.__re_ac_merge.case_6
  logos_eq_deep

theorem eo__24re_5fac_5fmerge.helper_3 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_3___re_ac_merge x_a0 x_a1 x_a2 =
      firstSome [EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24re_5fac_5fmerge.helper_4
  conv => lhs; unfold Eo.__eo_l_3___re_ac_merge
  unfold EoCases.__re_ac_merge.case_5
  logos_eq_deep

theorem eo__24re_5fac_5fmerge.helper_2 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___re_ac_merge x_a0 x_a1 x_a2 =
      firstSome [EoCases.__re_ac_merge.case_4 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24re_5fac_5fmerge.helper_3
  conv => lhs; unfold Eo.__eo_l_2___re_ac_merge
  unfold EoCases.__re_ac_merge.case_4
  logos_eq_deep

theorem eo__24re_5fac_5fmerge.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___re_ac_merge x_a0 x_a1 x_a2 =
      firstSome [EoCases.__re_ac_merge.case_3 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_4 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24re_5fac_5fmerge.helper_2
  conv => lhs; unfold Eo.__eo_l_1___re_ac_merge
  unfold EoCases.__re_ac_merge.case_3
  logos_eq_deep

/-- logos's `__re_ac_merge` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5fac_5fmerge.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __re_ac_merge x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_ac_merge.case_0 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_1 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_2 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_3 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_4 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_5 x_a0 x_a1 x_a2, EoCases.__re_ac_merge.case_6 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __re_ac_merge
  unfold EoCases.__re_ac_merge.case_0 EoCases.__re_ac_merge.case_1 EoCases.__re_ac_merge.case_2
  have hn := eo__24re_5fac_5fmerge.helper_1
  logos_eq_deep

theorem body_eo__24re_5fac_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter] x_a0) :
    body_eo__24re_5fac_5fmerge s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_ac_merge x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5fac_5fmerge.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24re_5fac_5fmerge
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with try_0_eo__24re_5fac_5fmerge_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with try_1_eo__24re_5fac_5fmerge_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24re_5fac_5fmerge_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  case_step with case_3_eo__24re_5fac_5fmerge_spec n ih s3 a0 a1 a2 x_a0 x_a1 x_a2 hinv3 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2
  case_step with case_4_eo__24re_5fac_5fmerge_spec n ih s4 a0 a1 a2 x_a0 x_a1 x_a2 hinv4 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3
  case_step with case_5_eo__24re_5fac_5fmerge_spec n ih s5 a0 a1 a2 x_a0 x_a1 x_a2 hinv5 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3 hc4
  case_step with case_6_eo__24re_5fac_5fmerge_spec n ih s6 a0 a1 a2 x_a0 x_a1 x_a2 hinv6 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3 hc4 hc5
  body_stuck hinv7 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 hc3 hc4 hc5 hc6 in EoCases.__re_ac_merge.case_0 EoCases.__re_ac_merge.case_1 EoCases.__re_ac_merge.case_2 EoCases.__re_ac_merge.case_3 EoCases.__re_ac_merge.case_4 EoCases.__re_ac_merge.case_5 EoCases.__re_ac_merge.case_6

theorem eo__24re_5fac_5fmerge_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5fac_5fmerge.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0
  unfold eo__24re_5fac_5fmerge
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24re_5fac_5fmerge s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__re_ac_merge x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5fac_5fmerge_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) hg_a0))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_0
  pat_unapply h_a1 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_0
  pat_unapply h_v8 as ⟨v11, v12, x_v11, x_v12, h_v11, h_v12, hn_v11, hn_v12⟩ using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v13, s2, hinv2, h_v13⟩ growing hG carrying h_v2 h_v5 h_v9 h_v11 h_v12 dropping h_a1 h_v4 h_v6 h_v8 hinv1 s1 v4 v6 v8
  pat_same v11 v13 with h_v11 h_v13 using hinv2 else hinv2 hG in EoCases.__re_concat_merge.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 dropping h_v11 h_v13 hinv2 s2 v11 v13
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v2 h_v5 h_v9 h_v12 h_v14 dropping hinv3 s3
  store_step with Store.apply_rep s4 v15 v5 _ _ hinv4 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v2 h_v9 h_v12 h_v14 dropping h_v15 h_v5 hinv4 s4 v15 v5
  store_step with Store.apply_rep s5 v16 v2 _ _ hinv5 h64 h_v16 h_v2 (by ns_tac) (by ns_tac) as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v9 h_v12 h_v14 dropping h_v16 h_v2 hinv5 s5 v16 v2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s6 hinv6 h64 as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v9 h_v12 h_v14 h_v17 dropping hinv6 s6
  store_step with Store.apply_rep s7 v18 v12 _ _ hinv7 h64 h_v18 h_v12 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v9 h_v14 h_v17 dropping h_v12 h_v18 hinv7 s7 v12 v18
  store_step with Store.apply_rep s8 v19 v9 _ _ hinv8 h64 h_v19 h_v9 (by ns_tac) (by ns_tac) as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v14 h_v17 dropping h_v19 h_v9 hinv8 s8 v19 v9
  step as ⟨e_v21, he_v21⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s9 e_v21 (by rw [he_v21]; rfl) h_v14 h_v17 h_v20 hinv9 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying dropping h_v14 h_v17 h_v20 he_v21 hinv9 e_v21 s9 v14 v17 v20
  case_done hinv10 hG with h_v21 in EoCases.__re_concat_merge.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v11 hn_v12

/-- Case 0 of `$re_concat_merge`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5fconcat_5fmerge
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_concat_merge.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2enone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_1
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_concat_merge.case_1 using hn_a0 hn_a1

/-- Case 1 of `$re_concat_merge`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5fconcat_5fmerge
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2enone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_none) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_concat_merge.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_2_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 h_v5 dropping h_a1 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 a0 _ _ hinv2 h64 h_v7 h_a0 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_a0 h_v7 hinv2 s2 v7
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v8 dropping h_v5 h_v9 hinv4 s4 v5 v9
  store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v8 dropping h_v10 h_v2 hinv5 s5 v10 v2
  store_step with Store.apply_rep s6 v8 v11 _ _ hinv6 h64 h_v8 h_v11 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying dropping h_v11 h_v8 hinv6 s6 v11 v8
  case_done hinv7 hG with h_v12 in EoCases.__re_concat_merge.case_2 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 2 of `$re_concat_merge`, called behind the test of its first pattern. -/
theorem try_2_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_2_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24re_5fconcat_5fmerge
  step with Store.head_is_spec s a1 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a1 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_concat_merge.case_2
  · simp only [ite_true]
    exact case_2_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_3_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_3
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_concat_merge.case_3
  case_done hinv2 hG with h_a1 in EoCases.__re_concat_merge.case_3 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 3 of `$re_concat_merge`, called behind the test of its first pattern. -/
theorem try_3_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_3_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24re_5fconcat_5fmerge
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_concat_merge.case_3
  · simp only [ite_true]
    exact case_3_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_4_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_concat_merge.case_4
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_concat_merge.case_4
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_concat_merge.case_4
  case_done hinv2 hG with h_a0 in EoCases.__re_concat_merge.case_4 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 4 of `$re_concat_merge`, called behind the test of its first pattern. -/
theorem try_4_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_4_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24re_5fconcat_5fmerge
  step with Store.head_is_spec s a1 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a1 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a1.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_concat_merge.case_4
  · simp only [ite_true]
    exact case_4_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_5_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_5_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_concat_merge.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_concat_merge.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with Store.apply_rep s1 v0 a0 _ _ hinv1 h64 h_v0 h_a0 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v2 a1 _ _ hinv3 h64 h_v2 h_a1 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v1 dropping h_a1 h_v2 hinv3 s3 v2
  store_step with CtorSpec.eo_str_2eto_5fre.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_v1 h_v3 dropping hinv4 s4
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v1 h_v3 h_v4 dropping hinv5 s5
  store_step with Store.apply_rep s6 v4 v5 _ _ hinv6 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v1 h_v3 dropping h_v4 h_v5 hinv6 s6 v4 v5
  store_step with Store.apply_rep s7 v3 v6 _ _ hinv7 h64 h_v3 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v1 dropping h_v3 h_v6 hinv7 s7 v3 v6
  store_step with Store.apply_rep s8 v1 v7 _ _ hinv8 h64 h_v1 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v1 h_v7 hinv8 s8 v1 v7
  case_done hinv9 hG with h_v8 in EoCases.__re_concat_merge.case_5 using hn_a0 hn_a1

/-- logos's `__re_concat_merge` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5fconcat_5fmerge.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __re_concat_merge x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_concat_merge.case_0 x_a0 x_a1, EoCases.__re_concat_merge.case_1 x_a0 x_a1, EoCases.__re_concat_merge.case_2 x_a0 x_a1, EoCases.__re_concat_merge.case_3 x_a0 x_a1, EoCases.__re_concat_merge.case_4 x_a0 x_a1, EoCases.__re_concat_merge.case_5 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __re_concat_merge
  unfold EoCases.__re_concat_merge.case_0 EoCases.__re_concat_merge.case_1 EoCases.__re_concat_merge.case_2 EoCases.__re_concat_merge.case_3 EoCases.__re_concat_merge.case_4 EoCases.__re_concat_merge.case_5
  logos_eq

theorem body_eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24re_5fconcat_5fmerge s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_concat_merge x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5fconcat_5fmerge.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24re_5fconcat_5fmerge
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with try_0_eo__24re_5fconcat_5fmerge_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with try_1_eo__24re_5fconcat_5fmerge_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  case_step with try_2_eo__24re_5fconcat_5fmerge_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1
  case_step with try_3_eo__24re_5fconcat_5fmerge_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2
  case_step with try_4_eo__24re_5fconcat_5fmerge_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2 hc3
  case_step with case_5_eo__24re_5fconcat_5fmerge_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4
  body_stuck hinv6 hG using hn_a0 hn_a1 hc0 hc1 hc2 hc3 hc4 hc5 in EoCases.__re_concat_merge.case_0 EoCases.__re_concat_merge.case_1 EoCases.__re_concat_merge.case_2 EoCases.__re_concat_merge.case_3 EoCases.__re_concat_merge.case_4 EoCases.__re_concat_merge.case_5

theorem eo__24re_5fconcat_5fmerge_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5fconcat_5fmerge.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24re_5fconcat_5fmerge
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24re_5fconcat_5fmerge s1 a0 a1) (fun s' t => Represents.rep s' t (__re_concat_merge x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5fconcat_5fmerge_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_0
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s2 _ _ rfl hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 dropping h_v2 h_v4 hinv2 s2 v2 v4
  pat_same v3 v5 with h_v3 h_v5 using hinv3 else hinv3 hG in EoCases.__re_flatten.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v3 h_v5 hinv3 s3 v3 v5
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s4 _ _ rfl hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v6 dropping hinv4 s4
  store_step with Store.apply_rep s5 v6 v7 _ _ hinv5 h64 h_v6 h_v7 (by ns_tac) (by ns_tac) as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v6 h_v7 hinv5 s5 v6 v7
  case_done hinv6 hG with h_v8 in EoCases.__re_flatten.case_0 using hn_a0 hn_a1 hn_v2 hn_v3

theorem case_1_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_1
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_1
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_1
  pat_unapply h_v6 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__re_flatten.case_1
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v3 h_v9 h_v10 dropping h_v5 h_v6 h_v7 hinv2 s2 v5 v6 v7
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__re_flatten.case_1
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v3 h_v10 dropping h_v11 h_v9 hinv3 s3 v11 v9
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s4 e_v13 (by rw [he_v13]; rfl) h_v12 h_v10 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying h_v3 dropping h_v10 h_v12 he_v13 hinv4 e_v13 s4 v10 v12
  store_step with ih.eo__24str_5fflatten s5 v13 _ hinv5 h64 (hG.rem hrem) h_v13 as ⟨v14, s6, hinv6, h_v14⟩ growing hG carrying h_v3 dropping h_v13 hinv5 s5 v13
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v15, s7, hinv7, h_v15⟩ growing hG carrying h_v3 h_v14 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v15 v3 _ _ hinv7 h64 (hG.rem hrem) h_v15 h_v3 as ⟨v16, s8, hinv8, h_v16⟩ growing hG carrying h_v14 dropping h_v15 h_v3 hinv7 s7 v15 v3
  store_step with ih.eo__24re_5fsplit_5fstr_5fto_5fre s8 v14 v16 _ _ hinv8 h64 (hG.rem hrem) h_v14 h_v16 as ⟨v17, s9, hinv9, h_v17⟩ growing hG carrying dropping h_v14 h_v16 hinv8 s8 v14 v16
  case_done hinv9 hG with h_v17 in EoCases.__re_flatten.case_1 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6 hn_v9 hn_v10

theorem case_2_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_2 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_2 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_2
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_2
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_2
  pat_unapply h_v6 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__re_flatten.case_2
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__re_flatten.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s2 hinv2 h64 as ⟨v14, s3, hinv3, h_v14⟩ growing hG carrying h_v3 h_v10 h_v12 h_v13 dropping h_v5 h_v6 h_v7 h_v9 hinv2 s2 v5 v6 v7 v9
  pat_same v12 v14 with h_v12 h_v14 using hinv3 else hinv3 hG in EoCases.__re_flatten.case_2
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s3 hinv3 h64 as ⟨v15, s4, hinv4, h_v15⟩ growing hG carrying h_v3 h_v10 h_v13 dropping h_v12 h_v14 hinv3 s3 v12 v14
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v16, s5, hinv5, h_v16⟩ growing hG carrying h_v3 h_v10 h_v13 h_v15 dropping hinv4 s4
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s5 hinv5 h64 as ⟨v17, s6, hinv6, h_v17⟩ growing hG carrying h_v3 h_v10 h_v13 h_v15 h_v16 dropping hinv5 s5
  store_step with Store.apply_rep s6 v17 v13 _ _ hinv6 h64 h_v17 h_v13 (by ns_tac) (by ns_tac) as ⟨v18, s7, hinv7, h_v18⟩ growing hG carrying h_v3 h_v10 h_v15 h_v16 dropping h_v13 h_v17 hinv6 s6 v13 v17
  store_step with Store.apply_rep s7 v18 v10 _ _ hinv7 h64 h_v18 h_v10 (by ns_tac) (by ns_tac) as ⟨v19, s8, hinv8, h_v19⟩ growing hG carrying h_v3 h_v15 h_v16 dropping h_v10 h_v18 hinv7 s7 v10 v18
  store_step with ih.eo__24re_5fflatten s8 v16 v19 _ _ hinv8 h64 (hG.rem hrem) h_v16 h_v19 as ⟨v20, s9, hinv9, h_v20⟩ growing hG carrying h_v3 h_v15 dropping h_v16 h_v19 hinv8 s8 v16 v19
  store_step with Store.literal_boolean_spec s9 true hinv9 h64 as ⟨v21, s10, hinv10, h_v21⟩ growing hG carrying h_v3 h_v15 h_v20 dropping hinv9 s9
  store_step with ih.eo__24re_5fflatten s10 v21 v3 _ _ hinv10 h64 (hG.rem hrem) h_v21 h_v3 as ⟨v22, s11, hinv11, h_v22⟩ growing hG carrying h_v15 h_v20 dropping h_v21 h_v3 hinv10 s10 v21 v3
  step as ⟨e_v23, he_v23⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s11 e_v23 (by rw [he_v23]; rfl) h_v15 h_v20 h_v22 hinv11 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b as ⟨v23, s12, hinv12, h_v23⟩ growing hG carrying dropping h_v15 h_v20 h_v22 he_v23 hinv11 e_v23 s11 v15 v20 v22
  case_done hinv12 hG with h_v23 in EoCases.__re_flatten.case_2 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6 hn_v9 hn_v10 hn_v12 hn_v13

theorem case_3_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_3_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_3 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_3 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_3
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_3
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_3
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_3
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v3 h_v6 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.literal_boolean_spec s3 false hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v3 h_v6 h_v8 dropping hinv3 s3
  store_step with ih.eo__24re_5fflatten s4 v9 v6 _ _ hinv4 h64 (hG.rem hrem) h_v9 h_v6 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v3 h_v8 dropping h_v6 h_v9 hinv4 s4 v6 v9
  store_step with Store.apply_mk_rep s5 v8 v10 _ _ hinv5 h64 h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v3 dropping h_v10 h_v8 hinv5 s5 v10 v8
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v3 h_v11 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v12 v3 _ _ hinv7 h64 (hG.rem hrem) h_v12 h_v3 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 dropping h_v12 h_v3 hinv7 s7 v12 v3
  store_step with Store.apply_mk_rep s8 v11 v13 _ _ hinv8 h64 h_v11 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v11 h_v13 hinv8 s8 v11 v13
  case_done hinv9 hG with h_v14 in EoCases.__re_flatten.case_3 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6

theorem case_4_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_4_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_4 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_4 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_4
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_4
  store_step with CtorSpec.eo_str_2eto_5fre.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_4
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 dropping h_v2 h_v4 hinv2 s2 v2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s3 e_v6 (by rw [he_v6]; rfl) h_v5 h_v3 hinv3 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_v3 h_v5 he_v6 hinv3 e_v6 s3 v3 v5
  store_step with ih.eo__24str_5fflatten s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v6 hinv4 s4 v6
  store_step with CtorSpec.eo_str_2eto_5fre.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v7 dropping hinv5 s5
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s6 _ _ rfl hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v7 h_v8 dropping hinv6 s6
  store_step with Store.apply_rep s7 v8 v9 _ _ hinv7 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_v7 dropping h_v8 h_v9 hinv7 s7 v8 v9
  store_step with ih.eo__24re_5fsplit_5fstr_5fto_5fre s8 v7 v10 _ _ hinv8 h64 (hG.rem hrem) h_v7 h_v10 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_v10 h_v7 hinv8 s8 v10 v7
  case_done hinv9 hG with h_v11 in EoCases.__re_flatten.case_4 using hn_a0 hn_a1 hn_v2 hn_v3

theorem case_5_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_5_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_5 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_5 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_5
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  store_step with Store.literal_boolean_spec s2 false hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a1 h_v1 dropping hinv2 s2
  store_step with ih.eo__24re_5fflatten s3 v2 a1 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v1 dropping h_a1 h_v2 hinv3 s3 v2
  store_step with Store.apply_mk_rep s4 v1 v3 _ _ hinv4 h64 h_v1 h_v3 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv4 s4 v1 v3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s5 hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_v4 dropping hinv5 s5
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s6 _ _ rfl hinv6 h64 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_v4 h_v5 dropping hinv6 s6
  store_step with Store.apply_rep s7 v5 v6 _ _ hinv7 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_v4 dropping h_v5 h_v6 hinv7 s7 v5 v6
  store_step with Store.apply_mk_rep s8 v4 v7 _ _ hinv8 h64 h_v4 h_v7 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying dropping h_v4 h_v7 hinv8 s8 v4 v7
  case_done hinv9 hG with h_v8 in EoCases.__re_flatten.case_5 using hn_a0 hn_a1

theorem case_6_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_6_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_6 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_6 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_6
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_6
  store_step with CtorSpec.eo_re_2eall.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__re_flatten.case_6 using hn_a0 hn_a1

theorem case_7_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_7_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_7 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_7
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 dropping h_a0 h_v0 hinv1 s1 v0
  pat_same a1 v1 with h_a1 h_v1 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_7
  store_step with CtorSpec.eo_re_2enone.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__re_flatten.case_7 using hn_a0 hn_a1

theorem case_8_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_8_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_8 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_8 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_8
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_8
  store_step with CtorSpec.eo_re_2e_2a.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 h_v3 dropping h_a0 h_a1 h_v0 hinv1 s1 v0
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_8
  store_step with CtorSpec.eo_re_2e_2a.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v3 dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v3 h_v5 dropping hinv3 s3
  store_step with ih.eo__24re_5fflatten s4 v6 v3 _ _ hinv4 h64 (hG.rem hrem) h_v6 h_v3 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v5 dropping h_v3 h_v6 hinv4 s4 v3 v6
  store_step with Store.apply_mk_rep s5 v5 v7 _ _ hinv5 h64 h_v5 h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_v5 h_v7 hinv5 s5 v5 v7
  case_done hinv6 hG with h_v8 in EoCases.__re_flatten.case_8 using hn_a0 hn_a1 hn_v2 hn_v3

theorem case_9_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_9_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_9 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_9 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_9
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_9
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_9
  store_step with CtorSpec.eo_re_2einter.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_9
  store_step with CtorSpec.eo_re_2einter.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v3 h_v6 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v3 h_v6 h_v8 dropping hinv3 s3
  store_step with ih.eo__24re_5fflatten s4 v9 v6 _ _ hinv4 h64 (hG.rem hrem) h_v9 h_v6 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v3 h_v8 dropping h_v6 h_v9 hinv4 s4 v6 v9
  store_step with Store.apply_mk_rep s5 v8 v10 _ _ hinv5 h64 h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v3 dropping h_v10 h_v8 hinv5 s5 v10 v8
  store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v3 h_v11 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v12 v3 _ _ hinv7 h64 (hG.rem hrem) h_v12 h_v3 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 dropping h_v12 h_v3 hinv7 s7 v12 v3
  store_step with Store.apply_mk_rep s8 v11 v13 _ _ hinv8 h64 h_v11 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v11 h_v13 hinv8 s8 v11 v13
  case_done hinv9 hG with h_v14 in EoCases.__re_flatten.case_9 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6

theorem case_10_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_10_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_10 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_10 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_10
  pat_unapply h_a1 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_10
  pat_unapply h_v2 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__re_flatten.case_10
  store_step with CtorSpec.eo_re_2eunion.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v3 h_v5 h_v6 dropping h_a0 h_a1 h_v0 h_v2 hinv1 s1 v0 v2
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_flatten.case_10
  store_step with CtorSpec.eo_re_2eunion.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v3 h_v6 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v3 h_v6 h_v8 dropping hinv3 s3
  store_step with ih.eo__24re_5fflatten s4 v9 v6 _ _ hinv4 h64 (hG.rem hrem) h_v9 h_v6 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v3 h_v8 dropping h_v6 h_v9 hinv4 s4 v6 v9
  store_step with Store.apply_mk_rep s5 v8 v10 _ _ hinv5 h64 h_v8 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v3 dropping h_v10 h_v8 hinv5 s5 v10 v8
  store_step with Store.literal_boolean_spec s6 false hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v3 h_v11 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v12 v3 _ _ hinv7 h64 (hG.rem hrem) h_v12 h_v3 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v11 dropping h_v12 h_v3 hinv7 s7 v12 v3
  store_step with Store.apply_mk_rep s8 v11 v13 _ _ hinv8 h64 h_v11 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v11 h_v13 hinv8 s8 v11 v13
  case_done hinv9 hG with h_v14 in EoCases.__re_flatten.case_10 using hn_a0 hn_a1 hn_v2 hn_v3 hn_v5 hn_v6

theorem case_11_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_11_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_flatten.case_11 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_11 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_11_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_flatten.case_11
  case_done hinv1 hG with h_a1 in EoCases.__re_flatten.case_11 using hn_a0 hn_a1

theorem cases_0_0_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_0 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_1 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_2 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_3 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_4 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_5 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_6 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_7 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24re_5fflatten_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [] ++ [EoCases.__re_flatten.case_0 x_a0 x_a1] ++ [EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0 hn_a1
  group_step with case_1_eo__24re_5fflatten_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1] ++ [EoCases.__re_flatten.case_1 x_a0 x_a1] ++ [EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hn_a1 hl_0
  group_step with case_2_eo__24re_5fflatten_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1] ++ [EoCases.__re_flatten.case_2 x_a0 x_a1] ++ [EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hn_a1 hl_0 hl_1
  group_step with case_3_eo__24re_5fflatten_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1] ++ [EoCases.__re_flatten.case_3 x_a0 x_a1] ++ [EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2
  group_step with case_4_eo__24re_5fflatten_spec n ih s4 a0 a1 x_a0 x_a1 hinv4 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1] ++ [EoCases.__re_flatten.case_4 x_a0 x_a1] ++ [EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3
  group_step with case_5_eo__24re_5fflatten_spec n ih s5 a0 a1 x_a0 x_a1 hinv5 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1] ++ [EoCases.__re_flatten.case_5 x_a0 x_a1] ++ [EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with case_6_eo__24re_5fflatten_spec n ih s6 a0 a1 x_a0 x_a1 hinv6 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1] ++ [EoCases.__re_flatten.case_6 x_a0 x_a1] ++ [EoCases.__re_flatten.case_7 x_a0 x_a1] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with case_7_eo__24re_5fflatten_spec n ih s7 a0 a1 x_a0 x_a1 hinv7 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1] ++ [EoCases.__re_flatten.case_7 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_flatten.case_8 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_9 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_10 x_a0 x_a1 = none ∧ EoCases.__re_flatten.case_11 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24re_5fflatten_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [] ++ [EoCases.__re_flatten.case_8 x_a0 x_a1] ++ [EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0 hn_a1
  group_step with case_9_eo__24re_5fflatten_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [EoCases.__re_flatten.case_8 x_a0 x_a1] ++ [EoCases.__re_flatten.case_9 x_a0 x_a1] ++ [EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hn_a1 hl_8
  group_step with case_10_eo__24re_5fflatten_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1] ++ [EoCases.__re_flatten.case_10 x_a0 x_a1] ++ [EoCases.__re_flatten.case_11 x_a0 x_a1] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hn_a1 hl_8 hl_9
  group_step with case_11_eo__24re_5fflatten_spec n ih s3 a0 a1 x_a0 x_a1 hinv3 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1] ++ [EoCases.__re_flatten.case_11 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_11⟩ using hn_a0 hn_a1 hl_8 hl_9 hl_10
  group_none hinv4 hG with ⟨hl_8, hl_9, hl_10, hl_11⟩

/-- logos's `__re_flatten` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5fflatten.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __re_flatten x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1, EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __re_flatten
  unfold EoCases.__re_flatten.case_0 EoCases.__re_flatten.case_1 EoCases.__re_flatten.case_2 EoCases.__re_flatten.case_3 EoCases.__re_flatten.case_4 EoCases.__re_flatten.case_5 EoCases.__re_flatten.case_6 EoCases.__re_flatten.case_7 EoCases.__re_flatten.case_8 EoCases.__re_flatten.case_9 EoCases.__re_flatten.case_10 EoCases.__re_flatten.case_11
  logos_eq

theorem body_eo__24re_5fflatten_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24re_5fflatten s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_flatten x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5fflatten.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24re_5fflatten
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  body_group_step with cases_0_0_eo__24re_5fflatten_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1, EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [] ++ [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] ++ [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hn_a1
  body_group_step with cases_0_1_eo__24re_5fflatten_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1
    split (show [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1, EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] = [EoCases.__re_flatten.case_0 x_a0 x_a1, EoCases.__re_flatten.case_1 x_a0 x_a1, EoCases.__re_flatten.case_2 x_a0 x_a1, EoCases.__re_flatten.case_3 x_a0 x_a1, EoCases.__re_flatten.case_4 x_a0 x_a1, EoCases.__re_flatten.case_5 x_a0 x_a1, EoCases.__re_flatten.case_6 x_a0 x_a1, EoCases.__re_flatten.case_7 x_a0 x_a1] ++ [EoCases.__re_flatten.case_8 x_a0 x_a1, EoCases.__re_flatten.case_9 x_a0 x_a1, EoCases.__re_flatten.case_10 x_a0 x_a1, EoCases.__re_flatten.case_11 x_a0 x_a1] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10, hl_11⟩ using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_stuck hinv2 hG using hn_a0 hn_a1 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 hl_11 in EoCases.__re_flatten.case_0 EoCases.__re_flatten.case_1 EoCases.__re_flatten.case_2 EoCases.__re_flatten.case_3 EoCases.__re_flatten.case_4 EoCases.__re_flatten.case_5 EoCases.__re_flatten.case_6 EoCases.__re_flatten.case_7 EoCases.__re_flatten.case_8 EoCases.__re_flatten.case_9 EoCases.__re_flatten.case_10 EoCases.__re_flatten.case_11

theorem eo__24re_5fflatten_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5fflatten.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24re_5fflatten
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 995#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24re_5fflatten s1 a0 a1) (fun s' t => Represents.rep s' t (__re_flatten x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_995 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_995 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5fflatten_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_is_unbound_wildcard.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__re_is_unbound_wildcard.case_0 x_a0 = some (__re_is_unbound_wildcard y0)
      | core.result.Result.Ok none => EoCases.__re_is_unbound_wildcard.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5fis_5funbound_5fwildcard
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_is_unbound_wildcard.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 h_v5 dropping h_a0 h_v1 h_v2 v1 v2
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_is_unbound_wildcard.case_0
  pat_unapply h_v5 as ⟨v8, v9, x_v8, x_v9, h_v8, h_v9, hn_v8, hn_v9⟩ using hinv1 else hinv1 hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s1 hinv1 h64 as ⟨v10, s2, hinv2, h_v10⟩ growing hG carrying h_v8 h_v9 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  pat_same v8 v10 with h_v8 h_v10 using hinv2 else hinv2 hG in EoCases.__re_is_unbound_wildcard.case_0
  pat_unapply h_v9 as ⟨v12, v13, x_v12, x_v13, h_v12, h_v13, hn_v12, hn_v13⟩ using hinv2 else hinv2 hG in EoCases.__re_is_unbound_wildcard.case_0
  pat_unapply h_v12 as ⟨v15, v16, x_v15, x_v16, h_v15, h_v16, hn_v15, hn_v16⟩ using hinv2 else hinv2 hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s2 hinv2 h64 as ⟨v17, s3, hinv3, h_v17⟩ growing hG carrying h_v13 h_v15 h_v16 dropping h_v10 h_v12 h_v8 h_v9 hinv2 s2 v10 v12 v8 v9
  pat_same v15 v17 with h_v15 h_v17 using hinv3 else hinv3 hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with CtorSpec.eo_re_2eallchar.constant s3 hinv3 h64 as ⟨v18, s4, hinv4, h_v18⟩ growing hG carrying h_v13 h_v16 dropping h_v15 h_v17 hinv3 s3 v15 v17
  pat_same v16 v18 with h_v16 h_v18 using hinv4 else hinv4 hG in EoCases.__re_is_unbound_wildcard.case_0
  pat_unapply h_v13 as ⟨v20, v21, x_v20, x_v21, h_v20, h_v21, hn_v20, hn_v21⟩ using hinv4 else hinv4 hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s4 hinv4 h64 as ⟨v22, s5, hinv5, h_v22⟩ growing hG carrying h_v20 h_v21 dropping h_v13 h_v16 h_v18 hinv4 s4 v13 v16 v18
  pat_same v20 v22 with h_v20 h_v22 using hinv5 else hinv5 hG in EoCases.__re_is_unbound_wildcard.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s5 _ _ rfl hinv5 h64 as ⟨v23, s6, hinv6, h_v23⟩ growing hG carrying h_v21 dropping h_v20 h_v22 hinv5 s5 v20 v22
  pat_same v21 v23 with h_v21 h_v23 using hinv6 else hinv6 hG in EoCases.__re_is_unbound_wildcard.case_0
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v24, s7, hinv7, h_v24⟩ growing hG carrying dropping h_v21 h_v23 hinv6 s6 v21 v23
  case_done hinv7 hG with h_v24 in EoCases.__re_is_unbound_wildcard.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5 hn_v8 hn_v9 hn_v12 hn_v13 hn_v15 hn_v16 hn_v20 hn_v21

/-- Case 0 of `$re_is_unbound_wildcard`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_is_unbound_wildcard.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__re_is_unbound_wildcard.case_0 x_a0 = some (__re_is_unbound_wildcard y0)
      | core.result.Result.Ok none => EoCases.__re_is_unbound_wildcard.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5fis_5funbound_5fwildcard
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_is_unbound_wildcard.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5fis_5funbound_5fwildcard_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_is_unbound_wildcard.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__re_is_unbound_wildcard.case_1 x_a0 = some (__re_is_unbound_wildcard y0)
      | core.result.Result.Ok none => EoCases.__re_is_unbound_wildcard.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5fis_5funbound_5fwildcard
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_is_unbound_wildcard.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_is_unbound_wildcard.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_is_unbound_wildcard.case_1
  store_step with CtorSpec.eo_re_2eallchar.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__re_is_unbound_wildcard.case_1
  case_again hinv2 hG with h_v2 in EoCases.__re_is_unbound_wildcard.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$re_is_unbound_wildcard`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_is_unbound_wildcard.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__re_is_unbound_wildcard.case_1 x_a0 = some (__re_is_unbound_wildcard y0)
      | core.result.Result.Ok none => EoCases.__re_is_unbound_wildcard.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5fis_5funbound_5fwildcard
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_is_unbound_wildcard.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5fis_5funbound_5fwildcard_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_is_unbound_wildcard.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          EoCases.__re_is_unbound_wildcard.case_2 x_a0 = some (__re_is_unbound_wildcard y0)
      | core.result.Result.Ok none => EoCases.__re_is_unbound_wildcard.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5fis_5funbound_5fwildcard
  have hG := Store.Grows.refl s
  store_step with Store.literal_boolean_spec s false hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping
  case_done hinv1 hG with h_v0 in EoCases.__re_is_unbound_wildcard.case_2 using hn_a0

/-- logos's `__re_is_unbound_wildcard` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5fis_5funbound_5fwildcard.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __re_is_unbound_wildcard x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_is_unbound_wildcard.case_0 x_a0, EoCases.__re_is_unbound_wildcard.case_1 x_a0, EoCases.__re_is_unbound_wildcard.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __re_is_unbound_wildcard
  unfold EoCases.__re_is_unbound_wildcard.case_0 EoCases.__re_is_unbound_wildcard.case_1 EoCases.__re_is_unbound_wildcard.case_2
  logos_eq

theorem step_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    step_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__re_is_unbound_wildcard x_a0)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          __re_is_unbound_wildcard x_a0 = __re_is_unbound_wildcard y0
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5fis_5funbound_5fwildcard.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold step_eo__24re_5fis_5funbound_5fwildcard
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  round_step with try_0_eo__24re_5fis_5funbound_5fwildcard_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 hbud using hn_a0
  round_step with try_1_eo__24re_5fis_5funbound_5fwildcard_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 hbud using hn_a0 hc0
  round_step with case_2_eo__24re_5fis_5funbound_5fwildcard_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc2⟩ growing hG carrying h_a0 hbud using hn_a0 hc0 hc1
  round_stuck hinv4 hG using hn_a0 hc0 hc1 hc2 in EoCases.__re_is_unbound_wildcard.case_0 EoCases.__re_is_unbound_wildcard.case_1 EoCases.__re_is_unbound_wildcard.case_2

theorem body_eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_is_unbound_wildcard x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 : Term) (s : Store) (x_a0 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 →
      body_eo__24re_5fis_5funbound_5fwildcard s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_is_unbound_wildcard x_a0)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 s x_a0 le_rfl hinv hrem h_a0
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 s x_a0 hk hinv hrem h_a0
  unfold body_eo__24re_5fis_5funbound_5fwildcard body_eo__24re_5fis_5funbound_5fwildcard_loop
  step with step_eo__24re_5fis_5funbound_5fwildcard_spec n ih s a0 x_a0 hinv h64 hrem h_a0 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24re_5fis_5funbound_5fwildcard at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24re_5fis_5funbound_5fwildcard_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5fis_5funbound_5fwildcard.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24re_5fis_5funbound_5fwildcard
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 996#u32 _ [a0] rfl
    (fun s1 => body_eo__24re_5fis_5funbound_5fwildcard s1 a0) (fun s' t => Represents.rep s' t (__re_is_unbound_wildcard x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_996 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_996 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5fis_5funbound_5fwildcard_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eall.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_0
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_nullable.case_0 using hn_a0

/-- Case 0 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5fnullable
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eall as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_all) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2enone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_1
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_nullable.case_1 using hn_a0

/-- Case 1 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5fnullable
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2enone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_none) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eallchar.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_2
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_nullable.case_2 using hn_a0

/-- Case 2 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_2_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24re_5fnullable
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eallchar as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_allchar) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_2
  · simp only [ite_true]
    exact case_2_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_3
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_is_str s1 e_v4 (by rw [he_v4]; rfl) h_v2 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 he_v4 hinv1 e_v4 s1 v1 v3
  store_step with Store.literal_boolean_spec s2 true hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  have h_req_v8 := (show requires_0_eo__24re_5fnullable s3 v4 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24re_5fnullable
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same v4 v5 with h_v4 h_v5 using hinv3 hG
    req_stuck h_v4 as hq_v4 using hinv3 hG
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_v4 h_v5 hinv3 s3 v4 v5
    step as ⟨e_v7, he_v7⟩
    store_step with Store.builtin_spec_eq s4 e_v7 (by rw [he_v7]; rfl) h_v2 h_v6 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v2 h_v6 he_v7 hinv4 e_v7 s4 v2 v6
    req_done hinv5 hG with h_v7 using hq_v4)
  store_step with h_req_v8 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying dropping h_req_v8 h_v2 h_v4 h_v5 hinv3 s3 v2 v4 v5
  case_done hinv6 hG with h_v8 in EoCases.__re_nullable.case_3 using hn_a0 hn_v1 hn_v2

/-- Case 3 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_3_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24re_5fnullable
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_3
  · simp only [ite_true]
    exact case_3_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_4
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_4
  store_step with Store.literal_boolean_spec s1 true hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__re_nullable.case_4 using hn_a0 hn_v1 hn_v2

/-- Case 4 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_4_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24re_5fnullable
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_4
  · simp only [ite_true]
    exact case_4_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_5_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_nullable.case_5
  store_step with CtorSpec.eo_re_2erange.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v4 dropping h_a0 h_v1 h_v2 h_v5 v1 v2 v5
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_5
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying dropping h_v4 h_v6 hinv1 s1 v4 v6
  case_done hinv2 hG with h_v7 in EoCases.__re_nullable.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 5 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_5_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_5_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_5_eo__24re_5fnullable
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2erange as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_range) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_5
  · simp only [ite_true]
    exact case_5_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_6_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_nullable.case_6
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_6
  store_step with ih.eo__24re_5fnullable s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24re_5fnullable s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_or s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__re_nullable.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 6 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_6_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_6_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_6_eo__24re_5fnullable
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_6
  · simp only [ite_true]
    exact case_6_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_7_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_nullable.case_7
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_7
  store_step with ih.eo__24re_5fnullable s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24re_5fnullable s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_and s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__re_nullable.case_7 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 7 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_7_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_7_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_7_eo__24re_5fnullable
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_7
  · simp only [ite_true]
    exact case_7_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_8_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_8_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_nullable.case_8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_8
  store_step with ih.eo__24re_5fnullable s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24re_5fnullable s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_and s3 e_v9 (by rw [he_v9]; rfl) h_v7 h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 he_v9 hinv3 e_v9 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__re_nullable.case_8 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 8 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_8_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_8_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_8_eo__24re_5fnullable
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_8
  · simp only [ite_true]
    exact case_8_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_9_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_9_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_nullable.case_9
  store_step with CtorSpec.eo_re_2ecomp.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_nullable.case_9
  store_step with ih.eo__24re_5fnullable s1 v2 _ hinv1 h64 (hG.rem hrem) h_v2 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v2 h_v3 hinv1 s1 v1 v2 v3
  step as ⟨e_v5, he_v5⟩
  store_step with Store.builtin_spec_not s2 e_v5 (by rw [he_v5]; rfl) h_v4 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v4 he_v5 hinv2 e_v5 s2 v4
  case_done hinv3 hG with h_v5 in EoCases.__re_nullable.case_9 using hn_a0 hn_v1 hn_v2

/-- Case 9 of `$re_nullable`, called behind the test of its first pattern. -/
theorem try_9_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_9_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_nullable.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_9_eo__24re_5fnullable
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2ecomp as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_comp) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_nullable.case_9
  · simp only [ite_true]
    exact case_9_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem cases_0_0_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_0 x_a0 = none ∧ EoCases.__re_nullable.case_1 x_a0 = none ∧ EoCases.__re_nullable.case_2 x_a0 = none ∧ EoCases.__re_nullable.case_3 x_a0 = none ∧ EoCases.__re_nullable.case_4 x_a0 = none ∧ EoCases.__re_nullable.case_5 x_a0 = none ∧ EoCases.__re_nullable.case_6 x_a0 = none ∧ EoCases.__re_nullable.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  group_step with try_0_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [] ++ [EoCases.__re_nullable.case_0 x_a0] ++ [EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with try_1_eo__24re_5fnullable_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0] ++ [EoCases.__re_nullable.case_1 x_a0] ++ [EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with try_2_eo__24re_5fnullable_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0] ++ [EoCases.__re_nullable.case_2 x_a0] ++ [EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with try_3_eo__24re_5fnullable_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0] ++ [EoCases.__re_nullable.case_3 x_a0] ++ [EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_step with try_4_eo__24re_5fnullable_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0] ++ [EoCases.__re_nullable.case_4 x_a0] ++ [EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  group_step with try_5_eo__24re_5fnullable_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0] ++ [EoCases.__re_nullable.case_5 x_a0] ++ [EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4
  group_step with try_6_eo__24re_5fnullable_spec n ih s6 a0 x_a0 hinv6 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s7, hinv7, hc6⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0] ++ [EoCases.__re_nullable.case_6 x_a0] ++ [EoCases.__re_nullable.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5
  group_step with try_7_eo__24re_5fnullable_spec n ih s7 a0 x_a0 hinv7 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s8, hinv8, hc7⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0] ++ [EoCases.__re_nullable.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6
  group_none hinv8 hG with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_1_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_nullable.case_8 x_a0 = none ∧ EoCases.__re_nullable.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  group_step with try_8_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] = [] ++ [EoCases.__re_nullable.case_8 x_a0] ++ [EoCases.__re_nullable.case_9 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with try_9_eo__24re_5fnullable_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] = [EoCases.__re_nullable.case_8 x_a0] ++ [EoCases.__re_nullable.case_9 x_a0] ++ [] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_none hinv2 hG with ⟨hl_8, hl_9⟩

/-- logos's `__re_nullable` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5fnullable.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __re_nullable x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0, EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __re_nullable
  unfold EoCases.__re_nullable.case_0 EoCases.__re_nullable.case_1 EoCases.__re_nullable.case_2 EoCases.__re_nullable.case_3 EoCases.__re_nullable.case_4 EoCases.__re_nullable.case_5 EoCases.__re_nullable.case_6 EoCases.__re_nullable.case_7 EoCases.__re_nullable.case_8 EoCases.__re_nullable.case_9
  logos_eq

theorem body_eo__24re_5fnullable_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24re_5fnullable s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_nullable x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5fnullable.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24re_5fnullable
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24re_5fnullable_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0, EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] = [] ++ [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] ++ [EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩ using hn_a0
  body_group_step with cases_0_1_eo__24re_5fnullable_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0, EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] = [EoCases.__re_nullable.case_0 x_a0, EoCases.__re_nullable.case_1 x_a0, EoCases.__re_nullable.case_2 x_a0, EoCases.__re_nullable.case_3 x_a0, EoCases.__re_nullable.case_4 x_a0, EoCases.__re_nullable.case_5 x_a0, EoCases.__re_nullable.case_6 x_a0, EoCases.__re_nullable.case_7 x_a0] ++ [EoCases.__re_nullable.case_8 x_a0, EoCases.__re_nullable.case_9 x_a0] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 in EoCases.__re_nullable.case_0 EoCases.__re_nullable.case_1 EoCases.__re_nullable.case_2 EoCases.__re_nullable.case_3 EoCases.__re_nullable.case_4 EoCases.__re_nullable.case_5 EoCases.__re_nullable.case_6 EoCases.__re_nullable.case_7 EoCases.__re_nullable.case_8 EoCases.__re_nullable.case_9

theorem eo__24re_5fnullable_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5fnullable.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24re_5fnullable
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 997#u32 _ [a0] rfl
    (fun s1 => body_eo__24re_5fnullable s1 a0) (fun s' t => Represents.rep s' t (__re_nullable x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_997 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_997 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5fnullable_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2eall.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_rev_comp.case_0
  store_step with CtorSpec.eo_re_2eall.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_rev_comp.case_0 using hn_a0

/-- Case 0 of `$re_rev_comp`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5frev_5fcomp
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2eall as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_all) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_comp.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_1_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_re_2enone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__re_rev_comp.case_1
  store_step with CtorSpec.eo_re_2enone.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__re_rev_comp.case_1 using hn_a0

/-- Case 1 of `$re_rev_comp`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5frev_5fcomp
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo_re_2enone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Eo.Term.UOp Eo.UserOp.re_none) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_comp.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_2_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_rev_comp.case_2
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_rev_comp.case_2
  store_step with CtorSpec.eo_re_2e_2a.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v2 h_v4 dropping hinv2 s2
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v5 v6 _ _ hinv4 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_v2 h_v4 dropping h_v5 h_v6 hinv4 s4 v5 v6
  store_step with ih.eo__24re_5frev_5fmap_5frev s5 v2 v7 _ _ hinv5 h64 (hG.rem hrem) h_v2 h_v7 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_v4 dropping h_v2 h_v7 hinv5 s5 v2 v7
  store_step with Store.apply_mk_rep s6 v4 v8 _ _ hinv6 h64 h_v4 h_v8 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying dropping h_v4 h_v8 hinv6 s6 v4 v8
  case_done hinv7 hG with h_v9 in EoCases.__re_rev_comp.case_2 using hn_a0 hn_v1 hn_v2

/-- Case 2 of `$re_rev_comp`, called behind the test of its first pattern. -/
theorem try_2_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_2_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_2_eo__24re_5frev_5fcomp
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_re_2e_2a as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_mult) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_comp.case_2
  · simp only [ite_true]
    exact case_2_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_3_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_rev_comp.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_rev_comp.case_3
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_rev_comp.case_3
  store_step with CtorSpec.eo_re_2einter.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v8 v9 _ _ hinv4 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 h_v9 hinv4 s4 v8 v9
  store_step with ih.eo__24re_5frev_5fmap_5frev s5 v5 v10 _ _ hinv5 h64 (hG.rem hrem) h_v5 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v7 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_mk_rep s6 v7 v11 _ _ hinv6 h64 h_v7 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 dropping h_v11 h_v7 hinv6 s6 v11 v7
  store_step with ih.eo__24re_5frev_5fcomp s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v12 dropping h_v2 hinv7 s7 v2
  store_step with Store.apply_mk_rep s8 v12 v13 _ _ hinv8 h64 h_v12 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv8 s8 v12 v13
  case_done hinv9 hG with h_v14 in EoCases.__re_rev_comp.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 3 of `$re_rev_comp`, called behind the test of its first pattern. -/
theorem try_3_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_3_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_3_eo__24re_5frev_5fcomp
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2einter as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_inter) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_comp.case_3
  · simp only [ite_true]
    exact case_3_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_4_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_rev_comp.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_rev_comp.case_4
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_rev_comp.case_4
  store_step with CtorSpec.eo_re_2eunion.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_str_2eto_5fre.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s3 _ _ rfl hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 h_v7 h_v8 dropping hinv3 s3
  store_step with Store.apply_rep s4 v8 v9 _ _ hinv4 h64 h_v8 h_v9 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v7 dropping h_v8 h_v9 hinv4 s4 v8 v9
  store_step with ih.eo__24re_5frev_5fmap_5frev s5 v5 v10 _ _ hinv5 h64 (hG.rem hrem) h_v5 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v7 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_mk_rep s6 v7 v11 _ _ hinv6 h64 h_v7 h_v11 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v2 dropping h_v11 h_v7 hinv6 s6 v11 v7
  store_step with ih.eo__24re_5frev_5fcomp s7 v2 _ hinv7 h64 (hG.rem hrem) h_v2 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v12 dropping h_v2 hinv7 s7 v2
  store_step with Store.apply_mk_rep s8 v12 v13 _ _ hinv8 h64 h_v12 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v12 h_v13 hinv8 s8 v12 v13
  case_done hinv9 hG with h_v14 in EoCases.__re_rev_comp.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 4 of `$re_rev_comp`, called behind the test of its first pattern. -/
theorem try_4_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    try_4_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_4_eo__24re_5frev_5fcomp
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2eunion as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_union) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_comp.case_4
  · simp only [ite_true]
    exact case_4_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0

theorem case_5_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__re_rev_comp.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__re_rev_comp.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__re_rev_comp.case_5 using hn_a0

/-- logos's `__re_rev_comp` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5frev_5fcomp.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __re_rev_comp x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_rev_comp.case_0 x_a0, EoCases.__re_rev_comp.case_1 x_a0, EoCases.__re_rev_comp.case_2 x_a0, EoCases.__re_rev_comp.case_3 x_a0, EoCases.__re_rev_comp.case_4 x_a0, EoCases.__re_rev_comp.case_5 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __re_rev_comp
  unfold EoCases.__re_rev_comp.case_0 EoCases.__re_rev_comp.case_1 EoCases.__re_rev_comp.case_2 EoCases.__re_rev_comp.case_3 EoCases.__re_rev_comp.case_4 EoCases.__re_rev_comp.case_5
  logos_eq

theorem body_eo__24re_5frev_5fcomp_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24re_5frev_5fcomp s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_rev_comp x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5frev_5fcomp.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24re_5frev_5fcomp
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with try_0_eo__24re_5frev_5fcomp_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with try_1_eo__24re_5frev_5fcomp_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with try_2_eo__24re_5frev_5fcomp_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  case_step with try_3_eo__24re_5frev_5fcomp_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2
  case_step with try_4_eo__24re_5frev_5fcomp_spec n ih s4 a0 x_a0 hinv4 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s5, hinv5, hc4⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3
  case_step with case_5_eo__24re_5frev_5fcomp_spec n ih s5 a0 x_a0 hinv5 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s6, hinv6, hc5⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1 hc2 hc3 hc4
  body_stuck hinv6 hG using hn_a0 hc0 hc1 hc2 hc3 hc4 hc5 in EoCases.__re_rev_comp.case_0 EoCases.__re_rev_comp.case_1 EoCases.__re_rev_comp.case_2 EoCases.__re_rev_comp.case_3 EoCases.__re_rev_comp.case_4 EoCases.__re_rev_comp.case_5

theorem eo__24re_5frev_5fcomp_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5frev_5fcomp.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24re_5frev_5fcomp
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 998#u32 _ [a0] rfl
    (fun s1 => body_eo__24re_5frev_5fcomp s1 a0) (fun s' t => Represents.rep s' t (__re_rev_comp x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_998 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_998 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5frev_5fcomp_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = some (__re_rev_map_rev y0 y1)
      | core.result.Result.Ok none => EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24re_5frev_5fmap_5frev
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_rev_map_rev.case_0
  store_step with CtorSpec.eo_str_2eto_5fre.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__re_rev_map_rev.case_0
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s1 _ _ rfl hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__re_rev_map_rev.case_0
  case_done hinv2 hG with h_a1 in EoCases.__re_rev_map_rev.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

/-- Case 0 of `$re_rev_map_rev`, called behind the test of its first pattern. -/
theorem try_0_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_0_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = some (__re_rev_map_rev y0 y1)
      | core.result.Result.Ok none => EoCases.__re_rev_map_rev.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24re_5frev_5fmap_5frev
  step with Store.head_is_spec s a0 1#u32 schema.Constructor.eo_str_2eto_5fre as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1, x_a0 ≠ (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) y1) := by
      intro y1 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_map_rev.case_0
  · simp only [ite_true]
    exact case_0_eo__24re_5frev_5fmap_5frev_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

theorem case_1_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = some (__re_rev_map_rev y0 y1)
      | core.result.Result.Ok none => EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24re_5frev_5fmap_5frev
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__re_rev_map_rev.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__re_rev_map_rev.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__re_rev_map_rev.case_1
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24re_5frev_5fcomp s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with Store.apply_mk_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with Store.apply_mk_rep s4 v9 a1 _ _ hinv4 h64 h_v9 h_a1 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_a1 h_v9 hinv4 s4 v9
  case_again hinv5 hG with h_v2 h_v10 in EoCases.__re_rev_map_rev.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- Case 1 of `$re_rev_map_rev`, called behind the test of its first pattern. -/
theorem try_1_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    try_1_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = some (__re_rev_map_rev y0 y1)
      | core.result.Result.Ok none => EoCases.__re_rev_map_rev.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_1_eo__24re_5frev_5fmap_5frev
  step with Store.head_is_spec s a0 2#u32 schema.Constructor.eo_re_2e_2b_2b as ⟨b, hf⟩
  cases b
  · have hne : ∀ y1 y2, x_a0 ≠ (Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.re_concat) y1) y2) := by
      intro y1 y2 he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_Term, Embed.enc_Term, Embed.uop])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__re_rev_map_rev.case_1
  · simp only [ite_true]
    exact case_1_eo__24re_5frev_5fmap_5frev_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1

/-- logos's `__re_rev_map_rev` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24re_5frev_5fmap_5frev.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __re_rev_map_rev x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__re_rev_map_rev.case_0 x_a0 x_a1, EoCases.__re_rev_map_rev.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __re_rev_map_rev
  unfold EoCases.__re_rev_map_rev.case_0 EoCases.__re_rev_map_rev.case_1
  logos_eq

theorem step_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__re_rev_map_rev x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __re_rev_map_rev x_a0 x_a1 = __re_rev_map_rev y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24re_5frev_5fmap_5frev.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24re_5frev_5fmap_5frev
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with try_0_eo__24re_5frev_5fmap_5frev_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with try_1_eo__24re_5frev_5fmap_5frev_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__re_rev_map_rev.case_0 EoCases.__re_rev_map_rev.case_1

theorem body_eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_rev_map_rev x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24re_5frev_5fmap_5frev s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__re_rev_map_rev x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24re_5frev_5fmap_5frev body_eo__24re_5frev_5fmap_5frev_loop
  step with step_eo__24re_5frev_5fmap_5frev_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24re_5frev_5fmap_5frev at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24re_5frev_5fmap_5frev_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24re_5frev_5fmap_5frev.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24re_5frev_5fmap_5frev
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 999#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24re_5frev_5fmap_5frev s1 a0 a1) (fun s' t => Represents.rep s' t (__re_rev_map_rev x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_999 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_999 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24re_5frev_5fmap_5frev_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
