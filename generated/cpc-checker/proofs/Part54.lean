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
  store_step with CtorSpec.eo__24emb_5ftsm_2eNone.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_translatable_smt_type.case_0
  store_step with Store.native_bool_spec s1 false hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_smt_type.case_0 using

/-- Case 0 of `$eo_translatable_smt_type`, called behind the test of its first pattern. -/
theorem try_0_eo__24eo_5ftranslatable_5fsmt_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    try_0_eo__24eo_5ftranslatable_5fsmt_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_smt_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_smt_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold try_0_eo__24eo_5ftranslatable_5fsmt_5ftype
  step with Store.head_is_spec s a0 0#u32 schema.Constructor.eo__24emb_5ftsm_2eNone as ⟨b, hf⟩
  cases b
  · have hne : x_a0 ≠ (Smtm.SmtType.None) := by
      intro he
      exact hf rfl _ h_a0.1 (by subst he; simp [Tree.HeadIs, Embed.embedded_enc_SmtType, Embed.enc_SmtType])
    have hG := Store.Grows.refl s
    simp only [Bool.false_eq_true, ite_false]
    no_match hinv hG in EoCases.__eo_translatable_smt_type.case_0
  · simp only [ite_true]
    exact case_0_eo__24eo_5ftranslatable_5fsmt_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0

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
  case_step with try_0_eo__24eo_5ftranslatable_5fsmt_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0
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

theorem case_0_eo__24eo_5ftranslatable_5fterm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fterm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_term.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_term.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fterm
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5fto_5fsmt s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  store_step with ih.eo__24smtx_5ftypeof s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_v0 hinv1 s1 v0
  store_step with ih.eo__24eo_5ftranslatable_5fsmt_5ftype s2 v1 _ hinv2 h64 (hG.rem hrem) h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__eo_translatable_term.case_0 using

/-- logos's `__eo_translatable_term` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fterm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_term x_a0 =
      (firstSome [EoCases.__eo_translatable_term.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_term
  unfold EoCases.__eo_translatable_term.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fterm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fterm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_term x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fterm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fterm
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fterm_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_term.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5fterm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fterm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fterm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fterm s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_term x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fterm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_type.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_type.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5ftype
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5fto_5fsmt_5ftype s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  store_step with ih.eo__24smtx_5ftype_5fwf s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_translatable_type.case_0 using

/-- logos's `__eo_translatable_type` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5ftype.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_type x_a0 =
      (firstSome [EoCases.__eo_translatable_type.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_type
  unfold EoCases.__eo_translatable_type.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5ftype_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5ftype s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_type x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5ftype.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5ftype
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5ftype_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_type.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5ftype_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5ftype.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5ftype
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5ftype s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_type x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5ftype_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fwf_5felem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fwf_5felem s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_wf_elem.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_wf_elem.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fwf_5felem
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5fto_5fsmt s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0
  store_step with ih.eo__24smtx_5ftypeof s1 v0 _ hinv1 h64 (hG.rem hrem) h_v0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_v0 hinv1 s1 v0
  store_step with ih.eo__24smtx_5ftype_5fwf_5fcomponent s2 v1 _ hinv2 h64 (hG.rem hrem) h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_v1 hinv2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__eo_translatable_wf_elem.case_0 using

/-- logos's `__eo_translatable_wf_elem` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fwf_5felem.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_wf_elem x_a0 =
      (firstSome [EoCases.__eo_translatable_wf_elem.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_wf_elem
  unfold EoCases.__eo_translatable_wf_elem.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fwf_5felem_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fwf_5felem s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_wf_elem x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fwf_5felem.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fwf_5felem
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fwf_5felem_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_wf_elem.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5fwf_5felem_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fwf_5felem.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fwf_5felem
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fwf_5felem s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_wf_elem x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fwf_5felem_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftranslatable_5fwf_5fterm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    case_0_eo__24eo_5ftranslatable_5fwf_5fterm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_translatable_wf_term.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_translatable_wf_term.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftranslatable_5fwf_5fterm
  have hG := Store.Grows.refl s
  store_step with ih.eo__24eo_5ftranslatable_5fterm s a0 _ hinv h64 hrem h_a0 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  store_step with ih.eo__24eo_5fto_5fsmt s1 a0 _ hinv1 h64 (hG.rem hrem) h_a0 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_v0 dropping h_a0 hinv1 s1
  store_step with ih.eo__24smtx_5ftypeof s2 v1 _ hinv2 h64 (hG.rem hrem) h_v1 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v0 dropping h_v1 hinv2 s2 v1
  store_step with ih.eo__24smtx_5ftype_5fwf s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_v0 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.native_spec_and s4 e_v4 (by rw [he_v4]; rfl) h_v0 h_v3 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying dropping h_v0 h_v3 he_v4 hinv4 e_v4 s4 v0 v3
  rw [← Bridge.native_and] at h_v4
  case_done hinv5 hG with h_v4 in EoCases.__eo_translatable_wf_term.case_0 using

/-- logos's `__eo_translatable_wf_term` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftranslatable_5fwf_5fterm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_translatable_wf_term x_a0 =
      (firstSome [EoCases.__eo_translatable_wf_term.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_translatable_wf_term
  unfold EoCases.__eo_translatable_wf_term.case_0
  logos_eq

theorem body_eo__24eo_5ftranslatable_5fwf_5fterm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftranslatable_5fwf_5fterm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_translatable_wf_term x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftranslatable_5fwf_5fterm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftranslatable_5fwf_5fterm
  have hG := Store.Grows.refl s
  case_step with case_0_eo__24eo_5ftranslatable_5fwf_5fterm_spec n ih s a0 x_a0 hinv h64 hrem h_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using
  body_stuck hinv1 hG using hc0 in EoCases.__eo_translatable_wf_term.case_0 splitting x_a0

theorem eo__24eo_5ftranslatable_5fwf_5fterm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftranslatable_5fwf_5fterm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftranslatable_5fwf_5fterm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftranslatable_5fwf_5fterm s1 a0) (fun s' t => Represents.rep s' t (__eo_translatable_wf_term x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftranslatable_5fwf_5fterm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
