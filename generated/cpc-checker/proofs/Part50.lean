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
open generated generated.part0 generated.part1 generated.part2 generated.part3 generated.part4 generated.part5 generated.part6 generated.part7 generated.part8 generated.part9 generated.part10 generated.part11 generated.part12

theorem case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_from_code.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_from_code.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_from_code.case_0
  store_step with CtorSpec.eo_Seq.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  store_step with CtorSpec.eo_Char.constant s2 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_v1 dropping hinv2 s2
  store_step with Store.apply_rep s3 v1 v2 _ _ hinv3 h64 h_v1 h_v2 (by ns_tac) (by ns_tac) as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_v1 h_v2 hinv3 s3 v1 v2
  case_done hinv4 hG with h_v3 in EoCases.__eo_typeof_str_from_code.case_0 using hn_a0

/-- logos's `__eo_typeof_str_from_code` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2efrom_5fcode.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_from_code x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_from_code.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_from_code
  unfold EoCases.__eo_typeof_str_from_code.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_from_code x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2efrom_5fcode.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_from_code.case_0

theorem eo__24eo_5ftypeof_5fstr_2efrom_5fcode_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2efrom_5fcode.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2efrom_5fcode
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_from_code x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_in_re.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_in_re.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_in_re.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_in_re.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_in_re.case_0
  store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 dropping h_v2 h_v4 hinv2 s2 v2 v4
  pat_same a1 v5 with h_a1 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_in_re.case_0
  store_step with CtorSpec.eo__24emb_5fBool.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying dropping h_a1 h_v5 hinv3 s3 v5
  case_done hinv4 hG with h_v6 in EoCases.__eo_typeof_str_in_re.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_in_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2ein_5fre.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_typeof_str_in_re x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_in_re.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_in_re
  unfold EoCases.__eo_typeof_str_in_re.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2ein_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftypeof_5fstr_2ein_5fre s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_in_re x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2ein_5fre.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5ftypeof_5fstr_2ein_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_typeof_str_in_re.case_0

theorem eo__24eo_5ftypeof_5fstr_2ein_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2ein_5fre.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftypeof_5fstr_2ein_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2ein_5fre s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_typeof_str_in_re x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2ein_5fre_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eindexof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eindexof s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_indexof.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_indexof.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eindexof
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_indexof.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_indexof.case_0
  pat_unapply h_a1 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_indexof.case_0
  store_step with CtorSpec.eo_Seq.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a2 h_v2 h_v5 h_v6 dropping h_a1 h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_indexof.case_0
  pat_same v6 v2 with h_v6 h_v2 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_indexof.case_0
  store_step with CtorSpec.eo_Int.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a2 dropping h_v2 h_v5 h_v6 h_v7 hinv2 s2 v2 v5 v6 v7
  pat_same a2 v8 with h_a2 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_indexof.case_0
  store_step with CtorSpec.eo_Int.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a2 h_v8 hinv3 s3 v8
  case_done hinv4 hG with h_v9 in EoCases.__eo_typeof_str_indexof.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v5 hn_v6

/-- logos's `__eo_typeof_str_indexof` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eindexof.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_indexof x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_indexof.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_indexof
  unfold EoCases.__eo_typeof_str_indexof.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eindexof_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2eindexof s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_indexof x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eindexof.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eindexof
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eindexof_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_indexof.case_0

theorem eo__24eo_5ftypeof_5fstr_2eindexof_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eindexof.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2eindexof
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eindexof s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_indexof x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eindexof_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_indexof_re.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_indexof_re.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_indexof_re.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_indexof_re.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_indexof_re.case_0
  store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 h_a2 dropping h_v2 h_v4 hinv2 s2 v2 v4
  pat_same a1 v5 with h_a1 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_indexof_re.case_0
  store_step with CtorSpec.eo_Int.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a2 dropping h_a1 h_v5 hinv3 s3 v5
  pat_same a2 v6 with h_a2 h_v6 using hinv4 else hinv4 hG in EoCases.__eo_typeof_str_indexof_re.case_0
  store_step with CtorSpec.eo_Int.constant s4 hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_a2 h_v6 hinv4 s4 v6
  case_done hinv5 hG with h_v7 in EoCases.__eo_typeof_str_indexof_re.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_indexof_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eindexof_5fre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_indexof_re x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_indexof_re.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_indexof_re
  unfold EoCases.__eo_typeof_str_indexof_re.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_indexof_re x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eindexof_5fre.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_indexof_re.case_0

theorem eo__24eo_5ftypeof_5fstr_2eindexof_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eindexof_5fre.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2eindexof_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_indexof_re x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_is_digit.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_is_digit.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_is_digit.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_is_digit.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_is_digit.case_0
  store_step with CtorSpec.eo__24emb_5fBool.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof_str_is_digit.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_is_digit` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eis_5fdigit.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_is_digit x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_is_digit.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_is_digit
  unfold EoCases.__eo_typeof_str_is_digit.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_is_digit x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eis_5fdigit.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_is_digit.case_0

theorem eo__24eo_5ftypeof_5fstr_2eis_5fdigit_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eis_5fdigit.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2eis_5fdigit
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_is_digit x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2elen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2elen s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_len.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_len.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2elen
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_len.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 dropping h_a0 h_v2 v2
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_len.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying dropping h_v1 h_v3 hinv1 s1 v1 v3
  case_done hinv2 hG with h_v4 in EoCases.__eo_typeof_str_len.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_len` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2elen.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_len x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_len.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_len
  unfold EoCases.__eo_typeof_str_len.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2elen_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2elen s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_len x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2elen.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2elen
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2elen_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_len.case_0

theorem eo__24eo_5ftypeof_5fstr_2elen_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2elen.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2elen
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2elen s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_len x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2elen_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2ereplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2ereplace s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_replace.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_replace.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2ereplace
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_replace.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_replace.case_0
  pat_unapply h_a1 as ⟨v5, v6, x_v5, x_v6, h_v5, h_v6, hn_v5, hn_v6⟩ using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_replace.case_0
  store_step with CtorSpec.eo_Seq.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a2 h_v2 h_v5 h_v6 dropping h_a1 h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v5 v7 with h_v5 h_v7 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_replace.case_0
  pat_same v6 v2 with h_v6 h_v2 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_replace.case_0
  pat_unapply h_a2 as ⟨v9, v10, x_v9, x_v10, h_v9, h_v10, hn_v9, hn_v10⟩ using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_replace.case_0
  store_step with CtorSpec.eo_Seq.constant s2 hinv2 h64 as ⟨v11, s3, hinv3, h_v11⟩ growing hG carrying h_v2 h_v9 h_v10 dropping h_a2 h_v5 h_v6 h_v7 hinv2 s2 v5 v6 v7
  pat_same v9 v11 with h_v9 h_v11 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_replace.case_0
  pat_same v10 v2 with h_v10 h_v2 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_replace.case_0
  store_step with CtorSpec.eo_Seq.constant s3 hinv3 h64 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying h_v2 dropping h_v10 h_v11 h_v9 hinv3 s3 v10 v11 v9
  store_step with Store.apply_rep s4 v12 v2 _ _ hinv4 h64 h_v12 h_v2 (by ns_tac) (by ns_tac) as ⟨v13, s5, hinv5, h_v13⟩ growing hG carrying dropping h_v12 h_v2 hinv4 s4 v12 v2
  case_done hinv5 hG with h_v13 in EoCases.__eo_typeof_str_replace.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v5 hn_v6 hn_v9 hn_v10

/-- logos's `__eo_typeof_str_replace` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2ereplace.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_replace x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_replace.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_replace
  unfold EoCases.__eo_typeof_str_replace.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2ereplace_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2ereplace s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_replace x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2ereplace.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2ereplace
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2ereplace_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_replace.case_0

theorem eo__24eo_5ftypeof_5fstr_2ereplace_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2ereplace.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2ereplace
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2ereplace s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_replace x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2ereplace_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_replace_re.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_replace_re.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 h_a2 dropping h_v2 h_v4 hinv2 s2 v2 v4
  pat_same a1 v5 with h_a1 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_replace_re.case_0
  pat_unapply h_a2 as ⟨v7, v8, x_v7, x_v8, h_v7, h_v8, hn_v7, hn_v8⟩ using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_Seq.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_a1 h_a2 h_v5 hinv3 s3 v5
  pat_same v7 v9 with h_v7 h_v9 using hinv4 else hinv4 hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_Char.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v8 dropping h_v7 h_v9 hinv4 s4 v7 v9
  pat_same v8 v10 with h_v8 h_v10 using hinv5 else hinv5 hG in EoCases.__eo_typeof_str_replace_re.case_0
  store_step with CtorSpec.eo_Seq.constant s5 hinv5 h64 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v8 hinv5 s5 v10 v8
  store_step with CtorSpec.eo_Char.constant s6 hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v11 dropping hinv6 s6
  store_step with Store.apply_rep s7 v11 v12 _ _ hinv7 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v11 h_v12 hinv7 s7 v11 v12
  case_done hinv8 hG with h_v13 in EoCases.__eo_typeof_str_replace_re.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v7 hn_v8

/-- logos's `__eo_typeof_str_replace_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2ereplace_5fre.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_replace_re x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_replace_re.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_replace_re
  unfold EoCases.__eo_typeof_str_replace_re.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_replace_re x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2ereplace_5fre.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_replace_re.case_0

theorem eo__24eo_5ftypeof_5fstr_2ereplace_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2ereplace_5fre.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2ereplace_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_replace_re x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2erev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2erev s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_rev.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_rev.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2erev
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_rev.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_rev.case_0
  store_step with CtorSpec.eo_Seq.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof_str_rev.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_rev` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2erev.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_rev x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_rev.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_rev
  unfold EoCases.__eo_typeof_str_rev.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2erev_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2erev s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_rev x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2erev.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2erev
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2erev_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_rev.case_0

theorem eo__24eo_5ftypeof_5fstr_2erev_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2erev.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2erev
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2erev s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_rev x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2erev_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2esubstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2esubstr s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_substr.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_substr.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2esubstr
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_substr.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_substr.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same a1 v4 with h_a1 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_substr.case_0
  store_step with CtorSpec.eo_Int.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a2 h_v2 dropping h_a1 h_v4 hinv2 s2 v4
  pat_same a2 v5 with h_a2 h_v5 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_substr.case_0
  store_step with CtorSpec.eo_Seq.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v2 dropping h_a2 h_v5 hinv3 s3 v5
  store_step with Store.apply_rep s4 v6 v2 _ _ hinv4 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v2 h_v6 hinv4 s4 v2 v6
  case_done hinv5 hG with h_v7 in EoCases.__eo_typeof_str_substr.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_substr` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2esubstr.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_substr x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_substr.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_substr
  unfold EoCases.__eo_typeof_str_substr.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2esubstr_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2esubstr s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_substr x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2esubstr.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2esubstr
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2esubstr_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_substr.case_0

theorem eo__24eo_5ftypeof_5fstr_2esubstr_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2esubstr.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2esubstr
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2esubstr s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_substr x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2esubstr_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_to_code.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_to_code.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_to_code.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_to_code.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_to_code.case_0
  store_step with CtorSpec.eo_Int.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof_str_to_code.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_to_code` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eto_5fcode.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_to_code x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_to_code.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_to_code
  unfold EoCases.__eo_typeof_str_to_code.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eto_5fcode_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2eto_5fcode s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_to_code x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eto_5fcode.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eto_5fcode
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_to_code.case_0

theorem eo__24eo_5ftypeof_5fstr_2eto_5fcode_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eto_5fcode.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2eto_5fcode
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eto_5fcode s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_to_code x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eto_5fcode_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_to_lower.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_to_lower.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_to_lower.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_to_lower.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_to_lower.case_0
  store_step with CtorSpec.eo_Seq.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  store_step with CtorSpec.eo_Char.constant s3 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_v5 dropping hinv3 s3
  store_step with Store.apply_rep s4 v5 v6 _ _ hinv4 h64 h_v5 h_v6 (by ns_tac) (by ns_tac) as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying dropping h_v5 h_v6 hinv4 s4 v5 v6
  case_done hinv5 hG with h_v7 in EoCases.__eo_typeof_str_to_lower.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_to_lower` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eto_5flower.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_to_lower x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_to_lower.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_to_lower
  unfold EoCases.__eo_typeof_str_to_lower.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eto_5flower_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2eto_5flower s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_to_lower x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eto_5flower.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eto_5flower
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_to_lower.case_0

theorem eo__24eo_5ftypeof_5fstr_2eto_5flower_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eto_5flower.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2eto_5flower
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eto_5flower s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_to_lower x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eto_5flower_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_to_re.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_to_re.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_to_re.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_to_re.case_0
  store_step with CtorSpec.eo_Char.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_to_re.case_0
  store_step with CtorSpec.eo_RegLan.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eo_typeof_str_to_re.case_0 using hn_a0 hn_v1 hn_v2

/-- logos's `__eo_typeof_str_to_re` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eto_5fre.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_str_to_re x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_to_re.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_to_re
  unfold EoCases.__eo_typeof_str_to_re.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eto_5fre_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fstr_2eto_5fre s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_to_re x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eto_5fre.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eto_5fre
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_str_to_re.case_0

theorem eo__24eo_5ftypeof_5fstr_2eto_5fre_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eto_5fre.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fstr_2eto_5fre
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eto_5fre s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_str_to_re x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eto_5fre_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fstr_2eupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fstr_2eupdate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_str_update.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_str_update.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fstr_2eupdate
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eo_typeof_str_update.case_0
  store_step with CtorSpec.eo_Seq.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_a2 h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eo_typeof_str_update.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_a2 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  pat_same a1 v4 with h_a1 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_update.case_0
  pat_unapply h_a2 as ⟨v6, v7, x_v6, x_v7, h_v6, h_v7, hn_v6, hn_v7⟩ using hinv2 else hinv2 hG in EoCases.__eo_typeof_str_update.case_0
  store_step with CtorSpec.eo_Seq.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v6 h_v7 dropping h_a1 h_a2 h_v4 hinv2 s2 v4
  pat_same v6 v8 with h_v6 h_v8 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_update.case_0
  pat_same v7 v2 with h_v7 h_v2 using hinv3 else hinv3 hG in EoCases.__eo_typeof_str_update.case_0
  store_step with CtorSpec.eo_Seq.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 dropping h_v6 h_v7 h_v8 hinv3 s3 v6 v7 v8
  store_step with Store.apply_rep s4 v9 v2 _ _ hinv4 h64 h_v9 h_v2 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v2 h_v9 hinv4 s4 v2 v9
  case_done hinv5 hG with h_v10 in EoCases.__eo_typeof_str_update.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v6 hn_v7

/-- logos's `__eo_typeof_str_update` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fstr_2eupdate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_str_update x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_str_update.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_str_update
  unfold EoCases.__eo_typeof_str_update.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fstr_2eupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fstr_2eupdate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_str_update x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fstr_2eupdate.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fstr_2eupdate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fstr_2eupdate_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_str_update.case_0

theorem eo__24eo_5ftypeof_5fstr_2eupdate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fstr_2eupdate.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fstr_2eupdate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fstr_2eupdate s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_str_update x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fstr_2eupdate_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fto_5fint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fto_5fint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_to_int.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_to_int.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fto_5fint
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Real.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_to_int.case_0
  store_step with CtorSpec.eo_Int.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof_to_int.case_0 using hn_a0

/-- logos's `__eo_typeof_to_int` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fto_5fint.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_to_int x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_to_int.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_to_int
  unfold EoCases.__eo_typeof_to_int.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fto_5fint_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fto_5fint s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_to_int x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fto_5fint.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fto_5fint
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fto_5fint_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_to_int.case_0

theorem eo__24eo_5ftypeof_5fto_5fint_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fto_5fint.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fto_5fint
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fto_5fint s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_to_int x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fto_5fint_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fto_5freal s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_to_real.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_to_real.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fto_5freal
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_to_real.case_0
  store_step with CtorSpec.eo_Real.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a0 h_v0 hinv1 s1 v0
  case_done hinv2 hG with h_v1 in EoCases.__eo_typeof_to_real.case_0 using hn_a0

/-- logos's `__eo_typeof_to_real` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fto_5freal.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eo_typeof_to_real x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_to_real.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_to_real
  unfold EoCases.__eo_typeof_to_real.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fto_5freal_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eo_5ftypeof_5fto_5freal s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_to_real x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fto_5freal.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eo_5ftypeof_5fto_5freal
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fto_5freal_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__eo_typeof_to_real.case_0

theorem eo__24eo_5ftypeof_5fto_5freal_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fto_5freal.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eo_5ftypeof_5fto_5freal
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fto_5freal s1 a0) (fun s' t => Represents.rep s' t (__eo_typeof_to_real x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fto_5freal_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5ftuple_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5ftuple s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_tuple.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_tuple.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5ftuple
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Tuple.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  step as ⟨e_v1, he_v1⟩
  store_step with Store.builtin_spec_list_len n ih.eo__24eo_5fis_5flist_5fnil s1 e_v1 (by rw [he_v1]; rfl) h_v0 h_a1 hinv1 h64 (hG.rem hrem) op_not_left_eo_Tuple as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 dropping h_v0 he_v1 hinv1 e_v1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_is_ok s2 e_v2 (by rw [he_v2]; rfl) h_v1 hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  store_step with Store.literal_boolean_spec s3 true hinv3 h64 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v2 dropping hinv3 s3
  have h_req_v7 := (show requires_0_eo__24eo_5ftypeof_5ftuple s4 v2 v3 a0 a1 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5ftypeof_5ftuple
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    req_same v2 v3 with h_v2 h_v3 using hinv4 hG
    req_stuck h_v2 as hq_v2 using hinv4 hG
    store_step with CtorSpec.eo_Tuple.constant s4 hinv4 h64 as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v2 h_v3 hinv4 s4 v2 v3
    store_step with Store.apply_rep s5 v4 a0 _ _ hinv5 h64 h_v4 h_a0 (by ns_tac) (by ns_tac) as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a1 dropping h_a0 h_v4 hinv5 s5 v4
    store_step with Store.apply_rep s6 v5 a1 _ _ hinv6 h64 h_v5 h_a1 (by ns_tac) (by ns_tac) as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying dropping h_a1 h_v5 hinv6 s6 v5
    req_done hinv7 hG with h_v6 using hq_v2)
  store_step with h_req_v7 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying dropping h_a1 h_req_v7 h_v2 h_v3 hinv4 s4 v2 v3
  case_done hinv8 hG with h_v7 in EoCases.__eo_typeof_tuple.case_0 using hn_a0 hn_a1

/-- logos's `__eo_typeof_tuple` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5ftuple.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eo_typeof_tuple x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_tuple.case_0 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_tuple
  unfold EoCases.__eo_typeof_tuple.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5ftuple_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eo_5ftypeof_5ftuple s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_tuple x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5ftuple.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eo_5ftypeof_5ftuple
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5ftuple_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  body_stuck hinv1 hG using hn_a0 hn_a1 hc0 in EoCases.__eo_typeof_tuple.case_0

theorem eo__24eo_5ftypeof_5ftuple_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5ftuple.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eo_5ftypeof_5ftuple
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 898#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24eo_5ftypeof_5ftuple s1 a0 a1) (fun s' t => Represents.rep s' t (__eo_typeof_tuple x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_898 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_898 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5ftuple_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5ftuple_2eselect_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5ftuple_2eselect s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_tuple_select.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_tuple_select.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5ftuple_2eselect
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_tuple_select.case_0
  store_step with CtorSpec.eo_Tuple.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_a2 dropping h_a0 h_v0 hinv1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a2 h_a1 hinv2 h64 (hG.rem hrem) op_not_left_eo_Tuple as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying dropping h_a1 h_a2 h_v1 he_v2 hinv2 e_v2 s2 v1
  case_done hinv3 hG with h_v2 in EoCases.__eo_typeof_tuple_select.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_typeof_tuple_select` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5ftuple_2eselect.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_tuple_select x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_tuple_select.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_tuple_select
  unfold EoCases.__eo_typeof_tuple_select.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5ftuple_2eselect_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5ftuple_2eselect s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_tuple_select x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5ftuple_2eselect.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5ftuple_2eselect
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5ftuple_2eselect_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_tuple_select.case_0

theorem eo__24eo_5ftypeof_5ftuple_2eselect_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5ftuple_2eselect.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5ftuple_2eselect
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 899#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24eo_5ftypeof_5ftuple_2eselect s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_tuple_select x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_899 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_899 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5ftuple_2eselect_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5ftuple_2eupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) (hn_a3 : x_a3 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5ftuple_2eupdate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_tuple_update.case_0 x_a0 x_a1 x_a2 x_a3 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_tuple_update.case_0 x_a0 x_a1 x_a2 x_a3 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5ftuple_2eupdate
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_tuple_update.case_0
  store_step with CtorSpec.eo_Tuple.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a1 h_a2 h_a3 dropping h_a0 h_v0 hinv1 s1 v0
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_nth n ih.eo__24eo_5fis_5flist_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a2 h_a1 hinv2 h64 (hG.rem hrem) op_not_left_eo_Tuple as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a2 h_a3 dropping h_a1 h_v1 he_v2 hinv2 e_v2 s2 v1
  have h_req_v3 := (show requires_0_eo__24eo_5ftypeof_5ftuple_2eupdate s3 a3 v2 a2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5ftypeof_5ftuple_2eupdate
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    req_same a3 v2 with h_a3 h_v2 using hinv3 hG
    req_stuck h_a3 as hq_a3 using hinv3 hG
    req_done hinv3 hG with h_a2 using hq_a3)
  store_step with h_req_v3 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying dropping h_a2 h_req_v3 h_v2 hinv3 s3 v2
  case_done hinv4 hG with h_v3 in EoCases.__eo_typeof_tuple_update.case_0 using hn_a0 hn_a1 hn_a2 hn_a3

/-- logos's `__eo_typeof_tuple_update` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5ftuple_2eupdate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hw_a3 : Valid.valid x_a3) :
    __eo_typeof_tuple_update x_a0 x_a1 x_a2 x_a3 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else if x_a3 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_tuple_update.case_0 x_a0 x_a1 x_a2 x_a3] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_tuple_update
  unfold EoCases.__eo_typeof_tuple_update.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5ftuple_2eupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 a3 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _) (x_a3 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (h_a3 : Represents.rep s a3 x_a3) :
    body_eo__24eo_5ftypeof_5ftuple_2eupdate s a0 a1 a2 a3 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_tuple_update x_a0 x_a1 x_a2 x_a3)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5ftuple_2eupdate.rust_eq x_a0 x_a1 x_a2 x_a3 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2) (by valid_tac hinv h_a3)]
  unfold body_eo__24eo_5ftypeof_5ftuple_2eupdate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  stuck_check h_a3 : x_a3 as hn_a3 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5ftuple_2eupdate_spec n ih s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3 hn_a0 hn_a1 hn_a2 hn_a3
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 h_a3 using hn_a0 hn_a1 hn_a2 hn_a3
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hn_a3 hc0 in EoCases.__eo_typeof_tuple_update.case_0

theorem eo__24eo_5ftypeof_5ftuple_2eupdate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5ftuple_2eupdate.Spec n := by
  intro s a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv h64 hrem h_a0 h_a1 h_a2 h_a3
  unfold eo__24eo_5ftypeof_5ftuple_2eupdate
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 900#u32 _ [a0, a1, a2, a3] rfl
    (fun s1 => body_eo__24eo_5ftypeof_5ftuple_2eupdate s1 a0 a1 a2 a3) (fun s' t => Represents.rep s' t (__eo_typeof_tuple_update x_a0 x_a1 x_a2 x_a3))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, b3, y0, y1, y2, y3, hargs, hb0, hb1, hb2, hb3, hr⟩ := ProgramSem.of_900 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      obtain rfl := Rep.functional hb3 (Represents.congr h_a3 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_900 ⟨a0, a1, a2, a3, x_a0, x_a1, x_a2, x_a3, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, Rep.mono hpre h_a3, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5ftuple_2eupdate_spec m (ih m hm) s1 a0 a1 a2 a3 x_a0 x_a1 x_a2 x_a3 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) (by congr_one h_a3 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fupdate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_update.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_update.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fupdate
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a1 in EoCases.__eo_typeof_update.case_0 using hn_a0 hn_a1 hn_a2

/-- logos's `__eo_typeof_update` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fupdate.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_update x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_update.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_update
  unfold EoCases.__eo_typeof_update.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fupdate_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fupdate s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_update x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fupdate.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fupdate
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fupdate_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_update.case_0

theorem eo__24eo_5ftypeof_5fupdate_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fupdate.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fupdate
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fupdate s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_update x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fupdate_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eo_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24eo_5ftypeof_5fzero_5fextend s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eo_typeof_zero_extend.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eo_typeof_zero_extend.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eo_5ftypeof_5fzero_5fextend
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_Int.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
  pat_same a0 v0 with h_a0 h_v0 using hinv1 else hinv1 hG in EoCases.__eo_typeof_zero_extend.case_0
  pat_unapply h_a2 as ⟨v2, v3, x_v2, x_v3, h_v2, h_v3, hn_v2, hn_v3⟩ using hinv1 else hinv1 hG in EoCases.__eo_typeof_zero_extend.case_0
  store_step with CtorSpec.eo_BitVec.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v2 h_v3 dropping h_a0 h_a2 h_v0 hinv1 s1 v0
  pat_same v2 v4 with h_v2 h_v4 using hinv2 else hinv2 hG in EoCases.__eo_typeof_zero_extend.case_0
  try simp only [num.Integer.from_u32_spec, num.Integer.neg_spec, num.Integer.toInt_ofInt, Std.bind_ok]
  store_step with Store.literal_int_neg_u32_spec s2 1#u32 (-1) (by scalar_tac) hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a1 h_v3 dropping h_v2 h_v4 hinv2 s2 v2 v4
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_gt s3 e_v6 (by rw [he_v6]; rfl) h_a1 h_v5 hinv3 h64 as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a1 h_v3 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  store_step with Store.literal_boolean_spec s4 true hinv4 h64 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a1 h_v3 h_v6 dropping hinv4 s4
  have h_req_v11 := (show requires_0_eo__24eo_5ftypeof_5fzero_5fextend s5 v6 v7 v3 a1 ⦃ r s' => s'.Inv ∧ s5.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold requires_0_eo__24eo_5ftypeof_5fzero_5fextend
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s5
    req_same v6 v7 with h_v6 h_v7 using hinv5 hG
    req_stuck h_v6 as hq_v6 using hinv5 hG
    store_step with CtorSpec.eo_BitVec.constant s5 hinv5 h64 as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a1 h_v3 dropping h_v6 h_v7 hinv5 s5 v6 v7
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_add s6 e_v9 (by rw [he_v9]; rfl) h_v3 h_a1 hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_v8 dropping h_a1 h_v3 he_v9 hinv6 e_v9 s6 v3
    store_step with Store.apply_mk_rep s7 v8 v9 _ _ hinv7 h64 h_v8 h_v9 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv7 s7 v8 v9
    req_done hinv8 hG with h_v10 using hq_v6)
  store_step with h_req_v11 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying dropping h_a1 h_req_v11 h_v3 h_v6 h_v7 hinv5 s5 v3 v6 v7
  case_done hinv9 hG with h_v11 in EoCases.__eo_typeof_zero_extend.case_0 using hn_a0 hn_a1 hn_a2 hn_v2 hn_v3

/-- logos's `__eo_typeof_zero_extend` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eo_5ftypeof_5fzero_5fextend.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __eo_typeof_zero_extend x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eo_typeof_zero_extend.case_0 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __eo_typeof_zero_extend
  unfold EoCases.__eo_typeof_zero_extend.case_0
  logos_eq

theorem body_eo__24eo_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) :
    body_eo__24eo_5ftypeof_5fzero_5fextend s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eo_typeof_zero_extend x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eo_5ftypeof_5fzero_5fextend.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24eo_5ftypeof_5fzero_5fextend
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24eo_5ftypeof_5fzero_5fextend_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  body_stuck hinv1 hG using hn_a0 hn_a1 hn_a2 hc0 in EoCases.__eo_typeof_zero_extend.case_0

theorem eo__24eo_5ftypeof_5fzero_5fextend_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eo_5ftypeof_5fzero_5fextend.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2
  unfold eo__24eo_5ftypeof_5fzero_5fextend
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eo_5ftypeof_5fzero_5fextend s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__eo_typeof_zero_extend x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eo_5ftypeof_5fzero_5fextend_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eval_5fsets_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eval_5fsets_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_inter.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_inter.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eval_5fsets_5finter
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_inter.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eval_sets_inter.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eval_sets_inter.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_a1 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  have h_ite_v19 := (show if_1_eo__24eval_5fsets_5finter s4 v9 v5 a1 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eval_5fsets_5finter
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v9 v9
      store_step with ih.eo__24are_5fdistinct_5fterms_5flist_5frec s5 v5 a1 v10 _ _ _ hinv5 h64 (hG.rem hrem) h_v5 h_a1 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v10 v10
      store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_v2 h_v5 h_v11 dropping
      have h_req_v14 := (show requires_0_eo__24eval_5fsets_5finter s7 v11 v12 v2 a1 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_0_eo__24eval_5fsets_5finter
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        req_same v11 v12 with h_v11 h_v12 using hinv7 hG
        req_stuck h_v11 as hq_v11 using hinv7 hG
        store_step with ih.eo__24eval_5fsets_5finter s7 v2 a1 _ _ hinv7 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v11 h_v12 v11 v12
        req_done hinv8 hG with h_v13 using hq_v11)
      store_step with h_req_v14 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_req_v14 h_v11 h_v12 v11 v12
      ite_done hinv9 hG with (eo_ite_true_rep _ hx_10 h_v14)
    · ite_branch hbv_10
      store_step with CtorSpec.eo__40_40TypedList_2econs.constant s4 hinv4 h64 as ⟨v15, s5, hinv5, h_v15⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v9 v9
      store_step with Store.apply_rep s5 v15 v5 _ _ hinv5 h64 h_v15 h_v5 (by ns_tac) (by ns_tac) as ⟨v16, s6, hinv6, h_v16⟩ growing hG carrying h_a1 h_v2 dropping h_v15 h_v5 v15 v5
      store_step with ih.eo__24eval_5fsets_5finter s6 v2 a1 _ _ hinv6 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v17, s7, hinv7, h_v17⟩ growing hG carrying h_v16 dropping h_a1 h_v2 hinv6 s6 v2
      store_step with Store.apply_mk_rep s7 v16 v17 _ _ hinv7 h64 h_v16 h_v17 as ⟨v18, s8, hinv8, h_v18⟩ growing hG carrying dropping h_v16 h_v17 hinv7 s7 v16 v17
      ite_done hinv8 hG with (eo_ite_false_rep _ hx_10 h_v18)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v19 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying dropping h_a1 h_ite_v19 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v19 in EoCases.__eval_sets_inter.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24eval_5fsets_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24eval_5fsets_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_inter.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_inter.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eval_5fsets_5finter
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_inter.case_1
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eval_sets_inter.case_1
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eval_sets_inter.case_1 using hn_a0 hn_a1 hn_v1 hn_v2

/-- logos's `__eval_sets_inter` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eval_5fsets_5finter.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eval_sets_inter x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eval_sets_inter.case_0 x_a0 x_a1, EoCases.__eval_sets_inter.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eval_sets_inter
  unfold EoCases.__eval_sets_inter.case_0 EoCases.__eval_sets_inter.case_1
  logos_eq

theorem body_eo__24eval_5fsets_5finter_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eval_5fsets_5finter s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eval_sets_inter x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eval_5fsets_5finter.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eval_5fsets_5finter
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eval_5fsets_5finter_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24eval_5fsets_5finter_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__eval_sets_inter.case_0 EoCases.__eval_sets_inter.case_1

theorem eo__24eval_5fsets_5finter_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eval_5fsets_5finter.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eval_5fsets_5finter
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 903#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24eval_5fsets_5finter s1 a0 a1) (fun s' t => Represents.rep s' t (__eval_sets_inter x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_903 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_903 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eval_5fsets_5finter_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eval_5fsets_5fminus_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24eval_5fsets_5fminus s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_minus.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_minus.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eval_5fsets_5fminus
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_minus.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eval_sets_minus.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eval_sets_minus.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_find n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_v7 h_a1 h_v5 hinv2 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  step as ⟨e_v9, he_v9⟩
  store_step with Store.builtin_spec_is_neg s3 e_v9 (by rw [he_v9]; rfl) h_v8 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v8 he_v9 hinv3 e_v9 s3 v8
  have h_ite_v19 := (show if_1_eo__24eval_5fsets_5fminus s4 v9 v5 a1 v2 ⦃ r s' => s'.Inv ∧ s4.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_1_eo__24eval_5fsets_5fminus
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s4
    rcases Store.boolean_value_term h_v9 with ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩ | ⟨hx_10, hbv_10⟩
    · ite_branch hbv_10
      store_step with ih.eo__24eo_5ftypeof s4 v5 _ hinv4 h64 (hG.rem hrem) h_v5 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v9 v9
      store_step with ih.eo__24are_5fdistinct_5fterms_5flist_5frec s5 v5 a1 v10 _ _ _ hinv5 h64 (hG.rem hrem) h_v5 h_a1 h_v10 as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v10 v10
      store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a1 h_v2 h_v5 h_v11 dropping hinv6 s6
      have h_req_v17 := (show requires_0_eo__24eval_5fsets_5fminus s7 v11 v12 v5 v2 a1 ⦃ r s' => s'.Inv ∧ s7.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_0_eo__24eval_5fsets_5fminus
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s7
        req_same v11 v12 with h_v11 h_v12 using hinv7 hG
        req_stuck h_v11 as hq_v11 using hinv7 hG
        store_step with CtorSpec.eo__40_40TypedList_2econs.constant s7 hinv7 h64 as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v11 h_v12 hinv7 s7 v11 v12
        store_step with Store.apply_rep s8 v13 v5 _ _ hinv8 h64 h_v13 h_v5 (by ns_tac) (by ns_tac) as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying h_a1 h_v2 dropping h_v13 h_v5 hinv8 s8 v13 v5
        store_step with ih.eo__24eval_5fsets_5fminus s9 v2 a1 _ _ hinv9 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v15, s10, hinv10, h_v15⟩ growing hG carrying h_a1 h_v2 h_v14 dropping hinv9 s9
        store_step with Store.apply_mk_rep s10 v14 v15 _ _ hinv10 h64 h_v14 h_v15 as ⟨v16, s11, hinv11, h_v16⟩ growing hG carrying h_a1 h_v2 dropping h_v14 h_v15 hinv10 s10 v14 v15
        req_done hinv11 hG with h_v16 using hq_v11)
      store_step with h_req_v17 as ⟨v17, s12, hinv12, h_v17⟩ growing hG carrying h_a1 h_v2 dropping h_req_v17 h_v11 h_v12 h_v5 hinv7 s7 v11 v12 v5
      ite_done hinv12 hG with (eo_ite_true_rep _ hx_10 h_v17)
    · ite_branch hbv_10
      store_step with ih.eo__24eval_5fsets_5fminus s4 v2 a1 _ _ hinv4 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v18, s5, hinv5, h_v18⟩ growing hG carrying dropping h_a1 h_v2 h_v5 h_v9 v2 v5 v9
      ite_done hinv5 hG with (eo_ite_false_rep _ hx_10 h_v18)
    · ite_branch hbv_10
      ite_stuck hinv4 hG with hx_10)
  store_step with h_ite_v19 as ⟨v19, s5, hinv5, h_v19⟩ growing hG carrying dropping h_a1 h_ite_v19 h_v2 h_v5 h_v9 hinv4 s4 v2 v5 v9
  case_done hinv5 hG with h_v19 in EoCases.__eval_sets_minus.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24eval_5fsets_5fminus_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24eval_5fsets_5fminus s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_minus.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_minus.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eval_5fsets_5fminus
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_minus.case_1
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_v1 h_v2 dropping h_a0
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__eval_sets_minus.case_1
  store_step with CtorSpec.eo__40_40TypedList_2enil.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with Store.apply_rep s2 v4 v2 _ _ hinv2 h64 h_v4 h_v2 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying dropping h_v2 h_v4 hinv2 s2 v2 v4
  case_done hinv3 hG with h_v5 in EoCases.__eval_sets_minus.case_1 using hn_a0 hn_a1 hn_v1 hn_v2

/-- logos's `__eval_sets_minus` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eval_5fsets_5fminus.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __eval_sets_minus x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eval_sets_minus.case_0 x_a0 x_a1, EoCases.__eval_sets_minus.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __eval_sets_minus
  unfold EoCases.__eval_sets_minus.case_0 EoCases.__eval_sets_minus.case_1
  logos_eq

theorem body_eo__24eval_5fsets_5fminus_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24eval_5fsets_5fminus s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eval_sets_minus x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eval_5fsets_5fminus.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24eval_5fsets_5fminus
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24eval_5fsets_5fminus_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24eval_5fsets_5fminus_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__eval_sets_minus.case_0 EoCases.__eval_sets_minus.case_1

theorem eo__24eval_5fsets_5fminus_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eval_5fsets_5fminus.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24eval_5fsets_5fminus
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 904#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24eval_5fsets_5fminus s1 a0 a1) (fun s' t => Represents.rep s' t (__eval_sets_minus x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_904 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_904 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eval_5fsets_5fminus_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24eval_5fsets_5fop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24eval_5fsets_5fop s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_op.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_op.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24eval_5fsets_5fop
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_0
  store_step with CtorSpec.eo_set_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eval_sets_op.case_0
  store_step with CtorSpec.eo__40_40TypedList_2econs.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with ih.eo__24set_5funion_5fto_5flist s2 v5 _ hinv2 h64 (hG.rem hrem) h_v5 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v7 dropping h_v5 hinv2 s2 v5
  store_step with ih.eo__24set_5funion_5fto_5flist s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v7 h_v8 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v10, he_v10⟩
  store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s4 e_v10 (by rw [he_v10]; rfl) h_v7 h_v8 h_v9 hinv4 h64 (hG.rem hrem) op_not_left_eo__40_40TypedList_2econs as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v7 h_v8 h_v9 he_v10 hinv4 e_v10 s4 v7 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__eval_sets_op.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24eval_5fsets_5fop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24eval_5fsets_5fop s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_op.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_op.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24eval_5fsets_5fop
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_1
  store_step with CtorSpec.eo_set_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eval_sets_op.case_1
  store_step with ih.eo__24set_5funion_5fto_5flist s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24set_5funion_5fto_5flist s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eval_5fsets_5finter s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eval_sets_op.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24eval_5fsets_5fop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24eval_5fsets_5fop s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__eval_sets_op.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__eval_sets_op.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24eval_5fsets_5fop
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__eval_sets_op.case_2
  store_step with CtorSpec.eo_set_2eminus.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__eval_sets_op.case_2
  store_step with ih.eo__24set_5funion_5fto_5flist s1 v5 _ hinv1 h64 (hG.rem hrem) h_v5 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 dropping h_v4 h_v5 h_v6 hinv1 s1 v4 v5 v6
  store_step with ih.eo__24set_5funion_5fto_5flist s2 v2 _ hinv2 h64 (hG.rem hrem) h_v2 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v7 dropping h_v2 hinv2 s2 v2
  store_step with ih.eo__24eval_5fsets_5fminus s3 v7 v8 _ _ hinv3 h64 (hG.rem hrem) h_v7 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v7 h_v8 hinv3 s3 v7 v8
  case_done hinv4 hG with h_v9 in EoCases.__eval_sets_op.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__eval_sets_op` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24eval_5fsets_5fop.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __eval_sets_op x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__eval_sets_op.case_0 x_a0, EoCases.__eval_sets_op.case_1 x_a0, EoCases.__eval_sets_op.case_2 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __eval_sets_op
  unfold EoCases.__eval_sets_op.case_0 EoCases.__eval_sets_op.case_1 EoCases.__eval_sets_op.case_2
  logos_eq

theorem body_eo__24eval_5fsets_5fop_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24eval_5fsets_5fop s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__eval_sets_op x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24eval_5fsets_5fop.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24eval_5fsets_5fop
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24eval_5fsets_5fop_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24eval_5fsets_5fop_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  case_step with case_2_eo__24eval_5fsets_5fop_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 using hn_a0 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hc0 hc1 hc2 in EoCases.__eval_sets_op.case_0 EoCases.__eval_sets_op.case_1 EoCases.__eval_sets_op.case_2

theorem eo__24eval_5fsets_5fop_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24eval_5fsets_5fop.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24eval_5fsets_5fop
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24eval_5fsets_5fop s1 a0) (fun s' t => Represents.rep s' t (__eval_sets_op x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24eval_5fsets_5fop_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24extract_5fantec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24extract_5fantec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__extract_antec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__extract_antec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24extract_5fantec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__extract_antec.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__extract_antec.case_0
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__extract_antec.case_0
  pat_same a1 v2 with h_a1 h_v2 using hinv1 else hinv1 hG in EoCases.__extract_antec.case_0
  case_done hinv1 hG with h_v5 in EoCases.__extract_antec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24extract_5fantec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24extract_5fantec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__extract_antec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__extract_antec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24extract_5fantec
  have hG := Store.Grows.refl s
  store_step with ih.eo__24extract_5fantec_5frec s a0 a1 _ _ hinv h64 hrem h_a0 h_a1 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  case_done hinv1 hG with h_v0 in EoCases.__extract_antec.case_1 using hn_a0 hn_a1

/-- logos's fall-through helpers of `__extract_antec`, each the program's cases from its first on. -/
theorem eo__24extract_5fantec.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___extract_antec x_a0 x_a1 =
      firstSome [EoCases.__extract_antec.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___extract_antec
  unfold EoCases.__extract_antec.case_1
  logos_eq_deep

/-- logos's `__extract_antec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24extract_5fantec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __extract_antec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__extract_antec.case_0 x_a0 x_a1, EoCases.__extract_antec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __extract_antec
  unfold EoCases.__extract_antec.case_0
  have hn := eo__24extract_5fantec.helper_1
  logos_eq_deep

theorem body_eo__24extract_5fantec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24extract_5fantec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__extract_antec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24extract_5fantec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24extract_5fantec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24extract_5fantec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24extract_5fantec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__extract_antec.case_0 EoCases.__extract_antec.case_1

theorem eo__24extract_5fantec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24extract_5fantec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24extract_5fantec
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24extract_5fantec s1 a0 a1) (fun s' t => Represents.rep s' t (__extract_antec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24extract_5fantec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24extract_5fantec_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24extract_5fantec_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__extract_antec_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__extract_antec_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24extract_5fantec_5frec
  have hG := Store.Grows.refl s
  pat_same a1 a0 with h_a1 h_a0 using hinv else hinv hG in EoCases.__extract_antec_rec.case_0
  store_step with Store.literal_boolean_spec s true hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying dropping h_a0 h_a1
  case_done hinv1 hG with h_v0 in EoCases.__extract_antec_rec.case_0 using hn_a0 hn_a1

theorem case_1_eo__24extract_5fantec_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24extract_5fantec_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__extract_antec_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__extract_antec_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24extract_5fantec_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__extract_antec_rec.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__extract_antec_rec.case_1
  store_step with CtorSpec.eo__3d_3e.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a1 h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__extract_antec_rec.case_1
  store_step with CtorSpec.eo_and.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a1 h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a1 h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with ih.eo__24extract_5fantec_5frec s3 v2 a1 _ _ hinv3 h64 (hG.rem hrem) h_v2 h_a1 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v8 dropping h_a1 h_v2 hinv3 s3 v2
  store_step with Store.apply_mk_rep s4 v8 v9 _ _ hinv4 h64 h_v8 h_v9 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v8 h_v9 hinv4 s4 v8 v9
  case_done hinv5 hG with h_v10 in EoCases.__extract_antec_rec.case_1 using hn_a0 hn_a1 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's fall-through helpers of `__extract_antec_rec`, each the program's cases from its first on. -/
theorem eo__24extract_5fantec_5frec.helper_1 (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___extract_antec_rec x_a0 x_a1 =
      firstSome [EoCases.__extract_antec_rec.case_1 x_a0 x_a1] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_1___extract_antec_rec
  unfold EoCases.__extract_antec_rec.case_1
  logos_eq_deep

/-- logos's `__extract_antec_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24extract_5fantec_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __extract_antec_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__extract_antec_rec.case_0 x_a0 x_a1, EoCases.__extract_antec_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __extract_antec_rec
  unfold EoCases.__extract_antec_rec.case_0
  have hn := eo__24extract_5fantec_5frec.helper_1
  logos_eq_deep

theorem body_eo__24extract_5fantec_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24extract_5fantec_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__extract_antec_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24extract_5fantec_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24extract_5fantec_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24extract_5fantec_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24extract_5fantec_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__extract_antec_rec.case_0 EoCases.__extract_antec_rec.case_1

theorem eo__24extract_5fantec_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24extract_5fantec_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24extract_5fantec_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 907#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24extract_5fantec_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__extract_antec_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_907 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_907 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24extract_5fantec_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24from_5fclause_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24from_5fclause s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__from_clause.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__from_clause.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24from_5fclause
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__from_clause.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__from_clause.case_0
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__from_clause.case_0
  store_step with Store.literal_boolean_spec s1 false hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_eq s2 e_v8 (by rw [he_v8]; rfl) h_v2 h_v7 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 dropping h_v7 he_v8 hinv2 e_v8 s2 v7
  have h_ite_v12 := (show if_0_eo__24from_5fclause s3 v8 v5 v2 ⦃ r s' => s'.Inv ∧ s3.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_0_eo__24from_5fclause
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s3
    rcases Store.boolean_value_term h_v8 with ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩ | ⟨hx_9, hbv_9⟩
    · ite_branch hbv_9
      ite_done hinv3 hG with (eo_ite_true_rep _ hx_9 h_v5)
    · ite_branch hbv_9
      store_step with CtorSpec.eo_or.constant s3 hinv3 h64 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v8 v8
      store_step with Store.apply_rep s4 v9 v5 _ _ hinv4 h64 h_v9 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 dropping h_v5 h_v9 v5 v9
      store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying dropping h_v10 h_v2 hinv5 s5 v10 v2
      ite_done hinv6 hG with (eo_ite_false_rep _ hx_9 h_v11)
    · ite_branch hbv_9
      ite_stuck hinv3 hG with hx_9)
  store_step with h_ite_v12 as ⟨v12, s4, hinv4, h_v12⟩ growing hG carrying dropping h_ite_v12 h_v2 h_v5 h_v8 hinv3 s3 v2 v5 v8
  case_done hinv4 hG with h_v12 in EoCases.__from_clause.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24from_5fclause_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24from_5fclause s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__from_clause.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__from_clause.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24from_5fclause
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__from_clause.case_1 using hn_a0

/-- logos's `__from_clause` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24from_5fclause.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __from_clause x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__from_clause.case_0 x_a0, EoCases.__from_clause.case_1 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __from_clause
  unfold EoCases.__from_clause.case_0 EoCases.__from_clause.case_1
  logos_eq

theorem body_eo__24from_5fclause_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24from_5fclause s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__from_clause x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24from_5fclause.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24from_5fclause
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24from_5fclause_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24from_5fclause_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__from_clause.case_0 EoCases.__from_clause.case_1

theorem eo__24from_5fclause_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24from_5fclause.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24from_5fclause
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24from_5fclause s1 a0) (fun s' t => Represents.rep s' t (__from_clause x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24from_5fclause_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fa_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hg_a0 : PinnedHead [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fa_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_a_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_a_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fa_5fnorm
  have hG := Store.Grows.refl s
  obtain ⟨_, _, _, hph_a0, hg_a0⟩ := hg_a0
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_bvxor op_nil_apply_eo_bvxor as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_a_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_a_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_a_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv1 s1 v6
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v7 hinv2 s2 v7
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v8 hinv3 s3 v8
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v4 h_v9 dropping h_v5 hinv4 s4 v5
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v4 h_v9 dropping h_v10 h_v2 hinv5 s5 v10 v2
    store_step with ih.eo__24get_5fa_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v4 dropping h_v11 h_v9 hinv6 s6 v11 v9
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_concat op_nil_apply_eo_concat as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v4 he_v13 hinv7 e_v13 s7 v12 v4
    case_done hinv8 hG with h_v13 in EoCases.__get_a_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__get_a_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fa_5fnorm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_a_norm x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_a_norm.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_a_norm
  unfold EoCases.__get_a_norm.case_0
  logos_eq

theorem body_eo__24get_5fa_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hg_a0 : PinnedHead [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) :
    body_eo__24get_5fa_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_a_norm x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fa_5fnorm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fa_5fnorm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24get_5fa_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hg_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__get_a_norm.case_0

theorem eo__24get_5fa_5fnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fa_5fnorm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0 hg_a0
  unfold eo__24get_5fa_5fnorm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5fa_5fnorm s1 a0) (fun s' t => Represents.rep s' t (__get_a_norm x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fa_5fnorm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn) hg_a0))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fa_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fa_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_a_norm_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_a_norm_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fa_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    store_step with ih.eo__24get_5fa_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_bvxor as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    case_done hinv3 hG with h_v8 in EoCases.__get_a_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    store_step with ih.eo__24get_5fa_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    case_done hinv3 hG with h_v8 in EoCases.__get_a_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    store_step with ih.eo__24get_5fa_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fa_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    case_done hinv3 hG with h_v8 in EoCases.__get_a_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_0
    store_step with ih.eo__24get_5fa_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_a2 h_v1 h_v4 h_v5 v1 v4 v5
    store_step with ih.eo__24get_5fa_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v6 dropping h_a1 h_v2 hinv1 s1 v2
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_concat as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying dropping h_a0 h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
    case_done hinv3 hG with h_v8 in EoCases.__get_a_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24get_5fa_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5fa_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_a_norm_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_a_norm_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5fa_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_a_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_a_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_a_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_a_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_a_norm_rec.case_1 using hn_a0 hn_a1 hn_a2

theorem case_2_eo__24get_5fa_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5fa_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_a_norm_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_a_norm_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5fa_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_a_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_a_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_a_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0 h_a2
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
    case_done hinv2 hG with h_v1 in EoCases.__get_a_norm_rec.case_2 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__get_a_norm_rec`, each the program's cases from its first on. -/
theorem eo__24get_5fa_5fnorm_5frec.helper_2 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___get_a_norm_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__get_a_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_2___get_a_norm_rec
  unfold EoCases.__get_a_norm_rec.case_2
  logos_eq_deep

theorem eo__24get_5fa_5fnorm_5frec.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___get_a_norm_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__get_a_norm_rec.case_1 x_a0 x_a1 x_a2, EoCases.__get_a_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24get_5fa_5fnorm_5frec.helper_2
  conv => lhs; unfold Eo.__eo_l_1___get_a_norm_rec
  unfold EoCases.__get_a_norm_rec.case_1
  logos_eq_deep

/-- logos's `__get_a_norm_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fa_5fnorm_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __get_a_norm_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_a_norm_rec.case_0 x_a0 x_a1 x_a2, EoCases.__get_a_norm_rec.case_1 x_a0 x_a1 x_a2, EoCases.__get_a_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __get_a_norm_rec
  unfold EoCases.__get_a_norm_rec.case_0
  have hn := eo__24get_5fa_5fnorm_5frec.helper_1
  logos_eq_deep

theorem body_eo__24get_5fa_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.bvxor, Eo.Term.UOp Eo.UserOp.str_concat, Eo.Term.UOp Eo.UserOp.re_concat, Eo.Term.UOp Eo.UserOp.concat] x_a0) :
    body_eo__24get_5fa_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_a_norm_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fa_5fnorm_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24get_5fa_5fnorm_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24get_5fa_5fnorm_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24get_5fa_5fnorm_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24get_5fa_5fnorm_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__get_a_norm_rec.case_0 EoCases.__get_a_norm_rec.case_1 EoCases.__get_a_norm_rec.case_2

theorem eo__24get_5fa_5fnorm_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fa_5fnorm_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0
  unfold eo__24get_5fa_5fnorm_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 910#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24get_5fa_5fnorm_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__get_a_norm_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_910 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_910 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fa_5fnorm_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) hg_a0))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_0
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_0
  store_step with CtorSpec.eo_or.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_0
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_or.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_or.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_1 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_1 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_1
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_1
  store_step with CtorSpec.eo_and.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_1
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_and.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_and.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_1 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_2_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_2 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_2 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_2
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_2
  store_step with CtorSpec.eo_re_2eunion.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_2
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_re_2eunion.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_re_2eunion.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_2 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_3_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_3_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_3 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_3_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_3
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_3
  store_step with CtorSpec.eo_re_2einter.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_3
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_re_2einter.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_re_2einter.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_3 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_4_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_4_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_4 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_4_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_4
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_4
  store_step with CtorSpec.eo_bvor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_4
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_bvor.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_bvor.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_4 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_5_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_5_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_5 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_5 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_5_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_5
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_5
  store_step with CtorSpec.eo_bvand.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_5
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_bvand.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_bvand.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fai_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_5 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_6_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_6_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_6 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_6 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_6_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_6
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_6
  store_step with CtorSpec.eo_bvxor.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_6
  store_step with CtorSpec.eo__40_40aci_5fsorted.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with CtorSpec.eo_bvxor.constant s2 hinv2 h64 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v5 h_v7 dropping hinv2 s2
  store_step with Store.apply_rep s3 v7 v8 _ _ hinv3 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v5 dropping h_v7 h_v8 hinv3 s3 v7 v8
  store_step with CtorSpec.eo_bvxor.constant s4 hinv4 h64 as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v5 h_v9 dropping hinv4 s4
  store_step with Store.apply_rep s5 v10 v5 _ _ hinv5 h64 h_v10 h_v5 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v2 h_v9 dropping h_v10 h_v5 hinv5 s5 v10 v5
  store_step with Store.apply_rep s6 v11 v2 _ _ hinv6 h64 h_v11 h_v2 (by ns_tac) (by ns_tac) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v9 dropping h_v11 h_v2 hinv6 s6 v11 v2
  store_step with ih.eo__24get_5fa_5fnorm s7 v12 _ hinv7 h64 (hG.rem hrem) h_v12 ⟨_, _, _, rfl, by simp⟩ as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_v9 dropping h_v12 hinv7 s7 v12
  store_step with Store.apply_mk_rep s8 v9 v13 _ _ hinv8 h64 h_v9 h_v13 as ⟨v14, s9, hinv9, h_v14⟩ growing hG carrying dropping h_v13 h_v9 hinv8 s8 v13 v9
  case_done hinv9 hG with h_v14 in EoCases.__get_aci_normal_form.case_6 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_7_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_7_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_7 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_7_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_7
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_7
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24get_5fa_5fnorm s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 ⟨_, _, _, rfl, by simp⟩ as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_aci_normal_form.case_7 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_8_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_8_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_8 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_8 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_8_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_8
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_8
  store_step with CtorSpec.eo_re_2e_2b_2b.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24get_5fa_5fnorm s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 ⟨_, _, _, rfl, by simp⟩ as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_aci_normal_form.case_8 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_9_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_9_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_9 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_9 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_9_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_9
  pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_aci_normal_form.case_9
  store_step with CtorSpec.eo_concat.constant s hinv h64 as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
  pat_same v4 v6 with h_v4 h_v6 using hinv1 else hinv1 hG in EoCases.__get_aci_normal_form.case_9
  store_step with CtorSpec.eo_concat.constant s1 hinv1 h64 as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v5 dropping h_v4 h_v6 hinv1 s1 v4 v6
  store_step with Store.apply_rep s2 v7 v5 _ _ hinv2 h64 h_v7 h_v5 (by ns_tac) (by ns_tac) as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 dropping h_v5 h_v7 hinv2 s2 v5 v7
  store_step with Store.apply_rep s3 v8 v2 _ _ hinv3 h64 h_v8 h_v2 (by ns_tac) (by ns_tac) as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_v2 h_v8 hinv3 s3 v2 v8
  store_step with ih.eo__24get_5fa_5fnorm s4 v9 _ hinv4 h64 (hG.rem hrem) h_v9 ⟨_, _, _, rfl, by simp⟩ as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying dropping h_v9 hinv4 s4 v9
  case_done hinv5 hG with h_v10 in EoCases.__get_aci_normal_form.case_9 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_10_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_10_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_aci_normal_form.case_10 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_10_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a0 in EoCases.__get_aci_normal_form.case_10 using hn_a0

theorem cases_0_0_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_0 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_1 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_2 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24get_5faci_5fnormal_5fform_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] = [] ++ [EoCases.__get_aci_normal_form.case_0 x_a0] ++ [EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24get_5faci_5fnormal_5fform_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] = [EoCases.__get_aci_normal_form.case_0 x_a0] ++ [EoCases.__get_aci_normal_form.case_1 x_a0] ++ [EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24get_5faci_5fnormal_5fform_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] = [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0] ++ [EoCases.__get_aci_normal_form.case_2 x_a0] ++ [EoCases.__get_aci_normal_form.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24get_5faci_5fnormal_5fform_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] = [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0] ++ [EoCases.__get_aci_normal_form.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_4 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_5 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_6 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24get_5faci_5fnormal_5fform_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] = [] ++ [EoCases.__get_aci_normal_form.case_4 x_a0] ++ [EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_step with case_5_eo__24get_5faci_5fnormal_5fform_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] = [EoCases.__get_aci_normal_form.case_4 x_a0] ++ [EoCases.__get_aci_normal_form.case_5 x_a0] ++ [EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_4
  group_step with case_6_eo__24get_5faci_5fnormal_5fform_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] = [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0] ++ [EoCases.__get_aci_normal_form.case_6 x_a0] ++ [EoCases.__get_aci_normal_form.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_4 hl_5
  group_step with case_7_eo__24get_5faci_5fnormal_5fform_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] = [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0] ++ [EoCases.__get_aci_normal_form.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_4 hl_5 hl_6
  group_none hinv4 hG with ⟨hl_4, hl_5, hl_6, hl_7⟩

theorem cases_0_2_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_2_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_aci_normal_form.case_8 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_9 x_a0 = none ∧ EoCases.__get_aci_normal_form.case_10 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_2_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  group_step with case_8_eo__24get_5faci_5fnormal_5fform_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [] ++ [EoCases.__get_aci_normal_form.case_8 x_a0] ++ [EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] from rfl)
    otherwise ⟨hl_8⟩ using hn_a0
  group_step with case_9_eo__24get_5faci_5fnormal_5fform_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [EoCases.__get_aci_normal_form.case_8 x_a0] ++ [EoCases.__get_aci_normal_form.case_9 x_a0] ++ [EoCases.__get_aci_normal_form.case_10 x_a0] from rfl)
    otherwise ⟨hl_9⟩ using hn_a0 hl_8
  group_step with case_10_eo__24get_5faci_5fnormal_5fform_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0] ++ [EoCases.__get_aci_normal_form.case_10 x_a0] ++ [] from rfl)
    otherwise ⟨hl_10⟩ using hn_a0 hl_8 hl_9
  group_none hinv3 hG with ⟨hl_8, hl_9, hl_10⟩

/-- logos's `__get_aci_normal_form` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5faci_5fnormal_5fform.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_aci_normal_form x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0, EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0, EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_aci_normal_form
  unfold EoCases.__get_aci_normal_form.case_0 EoCases.__get_aci_normal_form.case_1 EoCases.__get_aci_normal_form.case_2 EoCases.__get_aci_normal_form.case_3 EoCases.__get_aci_normal_form.case_4 EoCases.__get_aci_normal_form.case_5 EoCases.__get_aci_normal_form.case_6 EoCases.__get_aci_normal_form.case_7 EoCases.__get_aci_normal_form.case_8 EoCases.__get_aci_normal_form.case_9 EoCases.__get_aci_normal_form.case_10
  logos_eq

theorem body_eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) :
    body_eo__24get_5faci_5fnormal_5fform s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_aci_normal_form x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5faci_5fnormal_5fform.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5faci_5fnormal_5fform
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  body_group_step with cases_0_0_eo__24get_5faci_5fnormal_5fform_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0, EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0, EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [] ++ [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] ++ [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0, EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  body_group_step with cases_0_1_eo__24get_5faci_5fnormal_5fform_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0, EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0, EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0] ++ [EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] ++ [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] from rfl)
    otherwise ⟨hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  body_group_step with cases_0_2_eo__24get_5faci_5fnormal_5fform_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0, EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0, EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] = [EoCases.__get_aci_normal_form.case_0 x_a0, EoCases.__get_aci_normal_form.case_1 x_a0, EoCases.__get_aci_normal_form.case_2 x_a0, EoCases.__get_aci_normal_form.case_3 x_a0, EoCases.__get_aci_normal_form.case_4 x_a0, EoCases.__get_aci_normal_form.case_5 x_a0, EoCases.__get_aci_normal_form.case_6 x_a0, EoCases.__get_aci_normal_form.case_7 x_a0] ++ [EoCases.__get_aci_normal_form.case_8 x_a0, EoCases.__get_aci_normal_form.case_9 x_a0, EoCases.__get_aci_normal_form.case_10 x_a0] ++ [] from rfl)
    otherwise ⟨hl_8, hl_9, hl_10⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7
  body_stuck hinv3 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 hl_8 hl_9 hl_10 in EoCases.__get_aci_normal_form.case_0 EoCases.__get_aci_normal_form.case_1 EoCases.__get_aci_normal_form.case_2 EoCases.__get_aci_normal_form.case_3 EoCases.__get_aci_normal_form.case_4 EoCases.__get_aci_normal_form.case_5 EoCases.__get_aci_normal_form.case_6 EoCases.__get_aci_normal_form.case_7 EoCases.__get_aci_normal_form.case_8 EoCases.__get_aci_normal_form.case_9 EoCases.__get_aci_normal_form.case_10

theorem eo__24get_5faci_5fnormal_5fform_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5faci_5fnormal_5fform.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5faci_5fnormal_5fform
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5faci_5fnormal_5fform s1 a0) (fun s' t => Represents.rep s' t (__get_aci_normal_form x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5faci_5fnormal_5fform_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fai_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hg_a0 : PinnedHead [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fai_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_ai_norm.case_0 x_a0 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_ai_norm.case_0 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fai_5fnorm
  have hG := Store.Grows.refl s
  obtain ⟨_, _, _, hph_a0, hg_a0⟩ := hg_a0
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl | rfl | rfl
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_or op_nil_apply_eo_or as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_and op_nil_apply_eo_and as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_re_2eunion op_nil_apply_eo_re_2eunion as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_re_2einter op_nil_apply_eo_re_2einter as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 dropping
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 dropping
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_bvor op_nil_apply_eo_bvor as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying h_a0 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 h_v9 h_v10 h_v11 h_v12 dropping
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm.case_0
    simp only [Eo.Term.Apply.injEq] at hph_a0
    obtain ⟨⟨rfl, -⟩, -⟩ := hph_a0
    store_step with Store.apply_rep s v4 v5 _ _ hinv h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_a0 h_v1 v1
    store_step with Store.apply_rep s1 v6 v2 _ _ hinv1 h64 h_v6 h_v2 (by ns_tac) (by ns_tac) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v6 hinv1 s1 v6
    store_step with ih.eo__24eo_5ftypeof s2 v7 _ hinv2 h64 (hG.rem hrem) h_v7 as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v7 hinv2 s2 v7
    store_step with ih.eo__24eo_5fnil s3 v4 v8 _ _ hinv3 h64 (hG.rem hrem) h_v4 h_v8 as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_v2 h_v4 h_v5 dropping h_v8 hinv3 s3 v8
    store_step with Store.apply_rep s4 v4 v5 _ _ hinv4 h64 h_v4 h_v5 (by ns_tac) (by ns_tac) as ⟨v10, s5, hinv5, h_v10⟩ growing hG carrying h_v2 h_v4 h_v9 dropping h_v5 hinv4 s4 v5
    store_step with Store.apply_rep s5 v10 v2 _ _ hinv5 h64 h_v10 h_v2 (by ns_tac) (by ns_tac) as ⟨v11, s6, hinv6, h_v11⟩ growing hG carrying h_v4 h_v9 dropping h_v10 h_v2 hinv5 s5 v10 v2
    store_step with ih.eo__24get_5fai_5fnorm_5frec s6 v4 v9 v11 _ _ _ hinv6 h64 (hG.rem hrem) h_v4 h_v9 h_v11 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v12, s7, hinv7, h_v12⟩ growing hG carrying h_v4 dropping h_v11 h_v9 hinv6 s6 v11 v9
    step as ⟨e_v13, he_v13⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s7 e_v13 (by rw [he_v13]; rfl) h_v4 h_v12 hinv7 h64 (hG.rem hrem) op_not_left_eo_bvand op_nil_apply_eo_bvand as ⟨v13, s8, hinv8, h_v13⟩ growing hG carrying dropping h_v12 h_v4 he_v13 hinv7 e_v13 s7 v12 v4
    case_done hinv8 hG with h_v13 in EoCases.__get_ai_norm.case_0 using hn_a0 hn_v1 hn_v2 hn_v4 hn_v5

/-- logos's `__get_ai_norm` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fai_5fnorm.rust_eq (x_a0 : _) (hw_a0 : Valid.valid x_a0) :
    __get_ai_norm x_a0 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_ai_norm.case_0 x_a0] HasStuck.stuck) := by
  conv => lhs; unfold __get_ai_norm
  unfold EoCases.__get_ai_norm.case_0
  logos_eq

theorem body_eo__24get_5fai_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hg_a0 : PinnedHead [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) :
    body_eo__24get_5fai_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_ai_norm x_a0)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fai_5fnorm.rust_eq x_a0 (by valid_tac hinv h_a0)]
  unfold body_eo__24get_5fai_5fnorm
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  case_step with case_0_eo__24get_5fai_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hg_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  body_stuck hinv1 hG using hn_a0 hc0 in EoCases.__get_ai_norm.case_0

theorem eo__24get_5fai_5fnorm_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fai_5fnorm.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0 hg_a0
  unfold eo__24get_5fai_5fnorm
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24get_5fai_5fnorm s1 a0) (fun s' t => Represents.rep s' t (__get_ai_norm x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fai_5fnorm_spec m (ih m hm) s1 a0 x_a0 hinv1 h64 hrem1 (by congr_one h_a0 hn) hg_a0))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5fai_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5fai_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_ai_norm_rec.case_0 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_ai_norm_rec.case_0 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5fai_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl | rfl | rfl
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_or as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_and as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_re_2eunion as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_re_2einter as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 dropping
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 dropping
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_bvor as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 dropping
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_bvor as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying h_a0 h_a1 h_a2 h_v1 h_v2 h_v4 h_v5 h_v6 h_v7 h_v8 dropping
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5
  · skip
    pat_unapply h_a2 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_unapply h_v1 as ⟨v4, v5, x_v4, x_v5, h_v4, h_v5, hn_v4, hn_v5⟩ using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    pat_same v4 a0 with h_v4 h_a0 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_0
    store_step with ih.eo__24get_5fai_5fnorm_5frec s a0 a1 v5 _ _ _ hinv h64 hrem h_a0 h_a1 h_v5 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v6, s1, hinv1, h_v6⟩ growing hG carrying h_a0 h_a1 h_v2 dropping h_a2 h_v1 h_v4 h_v5 v1 v4 v5
    store_step with ih.eo__24get_5fai_5fnorm_5frec s1 a0 a1 v2 _ _ _ hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_v2 (by first | simp [Pinned] | (subst_vars; simp [Pinned])) as ⟨v7, s2, hinv2, h_v7⟩ growing hG carrying h_a0 h_v6 dropping h_a1 h_v2 hinv1 s1 v2
    step as ⟨e_v8, he_v8⟩
    store_step with Store.builtin_spec_list_concat n ih.eo__24eo_5fis_5flist_5fnil s2 e_v8 (by rw [he_v8]; rfl) h_a0 h_v6 h_v7 hinv2 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v8, s3, hinv3, h_v8⟩ growing hG carrying h_a0 dropping h_v6 h_v7 he_v8 hinv2 e_v8 s2 v6 v7
    step as ⟨e_v9, he_v9⟩
    store_step with Store.builtin_spec_list_setof n ih.eo__24eo_5fis_5flist_5fnil s3 e_v9 (by rw [he_v9]; rfl) h_a0 h_v8 hinv3 h64 (hG.rem hrem) op_not_left_eo_bvand as ⟨v9, s4, hinv4, h_v9⟩ growing hG carrying dropping h_a0 h_v8 he_v9 hinv3 e_v9 s3 v8
    case_done hinv4 hG with h_v9 in EoCases.__get_ai_norm_rec.case_0 using hn_a0 hn_a1 hn_a2 hn_v1 hn_v2 hn_v4 hn_v5

theorem case_1_eo__24get_5fai_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5fai_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_ai_norm_rec.case_1 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_ai_norm_rec.case_1 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5fai_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl | rfl | rfl
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2
  · skip
    pat_same a2 a1 with h_a2 h_a1 using hinv else hinv hG in EoCases.__get_ai_norm_rec.case_1
    case_done hinv hG with h_a1 in EoCases.__get_ai_norm_rec.case_1 using hn_a0 hn_a1 hn_a2

theorem case_2_eo__24get_5fai_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    case_2_eo__24get_5fai_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__get_ai_norm_rec.case_2 x_a0 x_a1 x_a2 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_ai_norm_rec.case_2 x_a0 x_a1 x_a2 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_2_eo__24get_5fai_5fnorm_5frec
  have hG := Store.Grows.refl s
  simp only [Pinned, List.mem_cons, List.not_mem_nil, or_false] at hg_a0
  rcases hg_a0 with rfl | rfl | rfl | rfl | rfl | rfl
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 h_a2 dropping
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_a2 h_v0 dropping
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2
  · skip
    store_step with Store.apply_rep s a0 a2 _ _ hinv h64 h_a0 h_a2 (by ns_tac) (by ns_tac) as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a1 dropping h_a0 h_a2
    store_step with Store.apply_rep s1 v0 a1 _ _ hinv1 h64 h_v0 h_a1 (by ns_tac) (by ns_tac) as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying dropping h_a1 h_v0 hinv1 s1 v0
    case_done hinv2 hG with h_v1 in EoCases.__get_ai_norm_rec.case_2 using hn_a0 hn_a1 hn_a2

/-- logos's fall-through helpers of `__get_ai_norm_rec`, each the program's cases from its first on. -/
theorem eo__24get_5fai_5fnorm_5frec.helper_2 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_2___get_ai_norm_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__get_ai_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  conv => lhs; unfold Eo.__eo_l_2___get_ai_norm_rec
  unfold EoCases.__get_ai_norm_rec.case_2
  logos_eq_deep

theorem eo__24get_5fai_5fnorm_5frec.helper_1 (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a2 : x_a2 ≠ Eo.Term.Stuck) :
    Eo.__eo_l_1___get_ai_norm_rec x_a0 x_a1 x_a2 =
      firstSome [EoCases.__get_ai_norm_rec.case_1 x_a0 x_a1 x_a2, EoCases.__get_ai_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck := by
  have hn := eo__24get_5fai_5fnorm_5frec.helper_2
  conv => lhs; unfold Eo.__eo_l_1___get_ai_norm_rec
  unfold EoCases.__get_ai_norm_rec.case_1
  logos_eq_deep

/-- logos's `__get_ai_norm_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5fai_5fnorm_5frec.rust_eq (x_a0 : _) (x_a1 : _) (x_a2 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) (hw_a2 : Valid.valid x_a2) :
    __get_ai_norm_rec x_a0 x_a1 x_a2 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else if x_a2 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_ai_norm_rec.case_0 x_a0 x_a1 x_a2, EoCases.__get_ai_norm_rec.case_1 x_a0 x_a1 x_a2, EoCases.__get_ai_norm_rec.case_2 x_a0 x_a1 x_a2] HasStuck.stuck) := by
  conv => lhs; unfold __get_ai_norm_rec
  unfold EoCases.__get_ai_norm_rec.case_0
  have hn := eo__24get_5fai_5fnorm_5frec.helper_1
  logos_eq_deep

theorem body_eo__24get_5fai_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 a2 : Term) (x_a0 : _) (x_a1 : _) (x_a2 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (h_a2 : Represents.rep s a2 x_a2) (hg_a0 : Pinned [Eo.Term.UOp Eo.UserOp.or, Eo.Term.UOp Eo.UserOp.and, Eo.Term.UOp Eo.UserOp.re_union, Eo.Term.UOp Eo.UserOp.re_inter, Eo.Term.UOp Eo.UserOp.bvor, Eo.Term.UOp Eo.UserOp.bvand] x_a0) :
    body_eo__24get_5fai_5fnorm_5frec s a0 a1 a2 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_ai_norm_rec x_a0 x_a1 x_a2)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5fai_5fnorm_5frec.rust_eq x_a0 x_a1 x_a2 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1) (by valid_tac hinv h_a2)]
  unfold body_eo__24get_5fai_5fnorm_5frec
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  stuck_check h_a2 : x_a2 as hn_a2 else hinv hG
  case_step with case_0_eo__24get_5fai_5fnorm_5frec_spec n ih s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2
  case_step with case_1_eo__24get_5fai_5fnorm_5frec_spec n ih s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0
  case_step with case_2_eo__24get_5fai_5fnorm_5frec_spec n ih s2 a0 a1 a2 x_a0 x_a1 x_a2 hinv2 h64 (hG.rem hrem) h_a0 h_a1 h_a2 hg_a0 hn_a0 hn_a1 hn_a2
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 h_a1 h_a2 using hn_a0 hn_a1 hn_a2 hc0 hc1
  body_stuck hinv3 hG using hn_a0 hn_a1 hn_a2 hc0 hc1 hc2 in EoCases.__get_ai_norm_rec.case_0 EoCases.__get_ai_norm_rec.case_1 EoCases.__get_ai_norm_rec.case_2

theorem eo__24get_5fai_5fnorm_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5fai_5fnorm_5frec.Spec n := by
  intro s a0 a1 a2 x_a0 x_a1 x_a2 hinv h64 hrem h_a0 h_a1 h_a2 hg_a0
  unfold eo__24get_5fai_5fnorm_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 913#u32 _ [a0, a1, a2] rfl
    (fun s1 => body_eo__24get_5fai_5fnorm_5frec s1 a0 a1 a2) (fun s' t => Represents.rep s' t (__get_ai_norm_rec x_a0 x_a1 x_a2))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, b2, y0, y1, y2, hargs, hb0, hb1, hb2, hr⟩ := ProgramSem.of_913 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      obtain rfl := Rep.functional hb2 (Represents.congr h_a2 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_913 ⟨a0, a1, a2, x_a0, x_a1, x_a2, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, Rep.mono hpre h_a2, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5fai_5fnorm_5frec_spec m (ih m hm) s1 a0 a1 a2 x_a0 x_a1 x_a2 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn) (by congr_one h_a2 hn) hg_a0))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

theorem case_0_eo__24get_5farg_5flist_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24get_5farg_5flist_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arg_list_rec.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__get_arg_list_rec.case_0 x_a0 x_a1 = some (__get_arg_list_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__get_arg_list_rec.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24get_5farg_5flist_5frec
  have hG := Store.Grows.refl s
  pat_unapply h_a0 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__get_arg_list_rec.case_0
  store_step with CtorSpec.eo__24eo_5fList_5fcons.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a1 h_v1 h_v2 dropping h_a0
  store_step with Store.apply_rep s1 v3 v2 _ _ hinv1 h64 h_v3 h_v2 (by ns_tac) (by ns_tac) as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a1 h_v1 dropping h_v2 h_v3 hinv1 s1 v2 v3
  store_step with Store.apply_rep s2 v4 a1 _ _ hinv2 h64 h_v4 h_a1 (by ns_tac) (by ns_tac) as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_v1 dropping h_a1 h_v4 hinv2 s2 v4
  case_again hinv3 hG with h_v1 h_v5 in EoCases.__get_arg_list_rec.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

theorem case_1_eo__24get_5farg_5flist_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24get_5farg_5flist_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, EoCases.__get_arg_list_rec.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          EoCases.__get_arg_list_rec.case_1 x_a0 x_a1 = some (__get_arg_list_rec y0 y1)
      | core.result.Result.Ok none => EoCases.__get_arg_list_rec.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24get_5farg_5flist_5frec
  have hG := Store.Grows.refl s
  case_done hinv hG with h_a1 in EoCases.__get_arg_list_rec.case_1 using hn_a0 hn_a1

/-- logos's `__get_arg_list_rec` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24get_5farg_5flist_5frec.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __get_arg_list_rec x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__get_arg_list_rec.case_0 x_a0 x_a1, EoCases.__get_arg_list_rec.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __get_arg_list_rec
  unfold EoCases.__get_arg_list_rec.case_0 EoCases.__get_arg_list_rec.case_1
  logos_eq

theorem step_eo__24get_5farg_5flist_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    step_eo__24get_5farg_5flist_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (Next.Done t) => Represents.rep s' t (__get_arg_list_rec x_a0 x_a1)
      | core.result.Result.Ok (Next.Again arr) =>
        s'.budget < s.budget ∧ ∃ (u0 : Term) (y0 : _) (u1 : Term) (y1 : _), arr.val = [u0, u1] ∧ Represents.rep s' u0 y0 ∧ Represents.rep s' u1 y1 ∧
          __get_arg_list_rec x_a0 x_a1 = __get_arg_list_rec y0 y1
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24get_5farg_5flist_5frec.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold step_eo__24get_5farg_5flist_5frec
  have hG := Store.Grows.refl s
  tick_step as ⟨s1, hinv1⟩ growing hG carrying h_a0 h_a1
  stuck_check h_a0 : x_a0 as hn_a0 else hinv1 hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv1 hG
  round_step with case_0_eo__24get_5farg_5flist_5frec_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc0⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1
  round_step with case_1_eo__24get_5farg_5flist_5frec_spec n ih s2 a0 a1 x_a0 x_a1 hinv2 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s3, hinv3, hc1⟩ growing hG carrying h_a0 h_a1 hbud using hn_a0 hn_a1 hc0
  round_stuck hinv3 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__get_arg_list_rec.case_0 EoCases.__get_arg_list_rec.case_1

theorem body_eo__24get_5farg_5flist_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24get_5farg_5flist_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_arg_list_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  refine (?_ : ∀ (k : Nat) (a0 a1 : Term) (s : Store) (x_a0 : _) (x_a1 : _), s.budget ≤ k → s.Inv → s.remaining ≤ n →
      Represents.rep s a0 x_a0 → Represents.rep s a1 x_a1 →
      body_eo__24get_5farg_5flist_5frec s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__get_arg_list_rec x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div) s.budget a0 a1 s x_a0 x_a1 le_rfl hinv hrem h_a0 h_a1
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihl a0 a1 s x_a0 x_a1 hk hinv hrem h_a0 h_a1
  unfold body_eo__24get_5farg_5flist_5frec body_eo__24get_5farg_5flist_5frec_loop
  step with step_eo__24get_5farg_5flist_5frec_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 as ⟨r, s1, hinv1, hg1, hr⟩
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
      unfold body_eo__24get_5farg_5flist_5frec at hrec
      apply WP.dspec_mono hrec
      loop_close hg1 heq

theorem eo__24get_5farg_5flist_5frec_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5farg_5flist_5frec.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24get_5farg_5flist_5frec
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 914#u32 _ [a0, a1] rfl
    (fun s1 => body_eo__24get_5farg_5flist_5frec s1 a0 a1) (fun s' t => Represents.rep s' t (__get_arg_list_rec x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, b1, y0, y1, hargs, hb0, hb1, hr⟩ := ProgramSem.of_914 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      obtain rfl := Rep.functional hb1 (Represents.congr h_a1 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_914 ⟨a0, a1, x_a0, x_a1, rfl, Rep.mono hpre h_a0, Rep.mono hpre h_a1, h⟩)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24get_5farg_5flist_5frec_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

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

theorem cases_0_0_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] d = __get_arith_poly_norm y0
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_0 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_1 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_2 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  group_round_step with case_0_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] = [] ++ [EoCases.__get_arith_poly_norm.case_0 x_a0] ++ [EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_round_step with case_1_eo__24get_5farith_5fpoly_5fnorm_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] = [EoCases.__get_arith_poly_norm.case_0 x_a0] ++ [EoCases.__get_arith_poly_norm.case_1 x_a0] ++ [EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_round_step with case_2_eo__24get_5farith_5fpoly_5fnorm_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] = [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0] ++ [EoCases.__get_arith_poly_norm.case_2 x_a0] ++ [EoCases.__get_arith_poly_norm.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_round_step with case_3_eo__24get_5farith_5fpoly_5fnorm_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] = [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0] ++ [EoCases.__get_arith_poly_norm.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24get_5farith_5fpoly_5fnorm_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24get_5farith_5fpoly_5fnorm s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some (Next.Done t)) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok (some (Next.Again arr)) =>
        ∃ (u0 : Term) (y0 : _), arr.val = [u0] ∧ Represents.rep s' u0 y0 ∧
          ∀ d, firstSome [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] d = __get_arith_poly_norm y0
      | core.result.Result.Ok none => EoCases.__get_arith_poly_norm.case_4 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_5 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_6 x_a0 = none ∧ EoCases.__get_arith_poly_norm.case_7 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24get_5farith_5fpoly_5fnorm
  have hG := Store.Grows.refl s
  group_round_step with case_4_eo__24get_5farith_5fpoly_5fnorm_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [] ++ [EoCases.__get_arith_poly_norm.case_4 x_a0] ++ [EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_round_step with case_5_eo__24get_5farith_5fpoly_5fnorm_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [EoCases.__get_arith_poly_norm.case_4 x_a0] ++ [EoCases.__get_arith_poly_norm.case_5 x_a0] ++ [EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] from rfl)
    otherwise ⟨hl_5⟩ using hn_a0 hl_4
  group_round_step with case_6_eo__24get_5farith_5fpoly_5fnorm_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0] ++ [EoCases.__get_arith_poly_norm.case_6 x_a0] ++ [EoCases.__get_arith_poly_norm.case_7 x_a0] from rfl)
    otherwise ⟨hl_6⟩ using hn_a0 hl_4 hl_5
  group_round_step with case_7_eo__24get_5farith_5fpoly_5fnorm_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0] ++ [EoCases.__get_arith_poly_norm.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_7⟩ using hn_a0 hl_4 hl_5 hl_6
  group_none hinv4 hG with ⟨hl_4, hl_5, hl_6, hl_7⟩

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
  body_group_round_step with cases_0_0_eo__24get_5farith_5fpoly_5fnorm_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 hbud
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0, EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [] ++ [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] ++ [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  body_group_round_step with cases_0_1_eo__24get_5farith_5fpoly_5fnorm_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0 hbud
    split (show [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0, EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] = [EoCases.__get_arith_poly_norm.case_0 x_a0, EoCases.__get_arith_poly_norm.case_1 x_a0, EoCases.__get_arith_poly_norm.case_2 x_a0, EoCases.__get_arith_poly_norm.case_3 x_a0] ++ [EoCases.__get_arith_poly_norm.case_4 x_a0, EoCases.__get_arith_poly_norm.case_5 x_a0, EoCases.__get_arith_poly_norm.case_6 x_a0, EoCases.__get_arith_poly_norm.case_7 x_a0] ++ [] from rfl)
    otherwise ⟨hl_4, hl_5, hl_6, hl_7⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  round_stuck hinv3 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 hl_5 hl_6 hl_7 in EoCases.__get_arith_poly_norm.case_0 EoCases.__get_arith_poly_norm.case_1 EoCases.__get_arith_poly_norm.case_2 EoCases.__get_arith_poly_norm.case_3 EoCases.__get_arith_poly_norm.case_4 EoCases.__get_arith_poly_norm.case_5 EoCases.__get_arith_poly_norm.case_6 EoCases.__get_arith_poly_norm.case_7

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
  case_step with case_0_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 using hn_a0
  case_step with case_1_eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 using hn_a0 hc0
  body_stuck hinv2 hG using hn_a0 hc0 hc1 in EoCases.__get_arith_poly_norm_summands.case_0 EoCases.__get_arith_poly_norm_summands.case_1

theorem eo__24get_5farith_5fpoly_5fnorm_5fsummands_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24get_5farith_5fpoly_5fnorm_5fsummands.Spec n := by
  intro s a0 x_a0 hinv h64 hrem h_a0
  unfold eo__24get_5farith_5fpoly_5fnorm_5fsummands
  apply WP.dspec_mono (Store.framed_cached s hinv hrem 916#u32 _ [a0] rfl
    (fun s1 => body_eo__24get_5farith_5fpoly_5fnorm_5fsummands s1 a0) (fun s' t => Represents.rep s' t (__get_arith_poly_norm_summands x_a0))
    (by intro _ _ _ hn h; congr_one h hn)
    (by
      intro s1 res hn hsem
      obtain ⟨b0, y0, hargs, hb0, hr⟩ := ProgramSem.of_916 hsem
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl⟩ := hargs
      obtain rfl := Rep.functional hb0 (Represents.congr h_a0 hn)
      exact hr)
    (by
      intro s1 res hpre h
      exact ProgramSem.to_916 ⟨a0, x_a0, rfl, Rep.mono hpre h_a0, h⟩)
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
      store_step with Store.literal_int_u32_spec s2 0#u32 (0) (by scalar_tac) hinv2 h64 as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_v1 dropping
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

theorem cases_0_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_0_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_0 x_a0 = none ∧ EoCases.__get_bv_poly_norm_rec.case_1 x_a0 = none ∧ EoCases.__get_bv_poly_norm_rec.case_2 x_a0 = none ∧ EoCases.__get_bv_poly_norm_rec.case_3 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_0_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  group_step with case_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] = [] ++ [EoCases.__get_bv_poly_norm_rec.case_0 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] from rfl)
    otherwise ⟨hl_0⟩ using hn_a0
  group_step with case_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] = [EoCases.__get_bv_poly_norm_rec.case_0 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_1 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] from rfl)
    otherwise ⟨hl_1⟩ using hn_a0 hl_0
  group_step with case_2_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s2 a0 x_a0 hinv2 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s3, hinv3, hc2⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] = [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_2 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_3 x_a0] from rfl)
    otherwise ⟨hl_2⟩ using hn_a0 hl_0 hl_1
  group_step with case_3_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s3 a0 x_a0 hinv3 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s4, hinv4, hc3⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] = [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_3 x_a0] ++ [] from rfl)
    otherwise ⟨hl_3⟩ using hn_a0 hl_0 hl_1 hl_2
  group_none hinv4 hG with ⟨hl_0, hl_1, hl_2, hl_3⟩

theorem cases_0_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec (n : Nat) (ih : Specs n) (s : Store) (a0 : Term) (x_a0 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    cases_0_1_eo__24get_5fbv_5fpoly_5fnorm_5frec s a0 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, (∀ d, firstSome [EoCases.__get_bv_poly_norm_rec.case_4 x_a0] d = res) ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__get_bv_poly_norm_rec.case_4 x_a0 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold cases_0_1_eo__24get_5fbv_5fpoly_5fnorm_5frec
  have hG := Store.Grows.refl s
  group_step with case_4_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_4 x_a0] = [] ++ [EoCases.__get_bv_poly_norm_rec.case_4 x_a0] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0
  group_none hinv1 hG with hl_4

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
  body_group_step with cases_0_0_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0, EoCases.__get_bv_poly_norm_rec.case_4 x_a0] = [] ++ [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_4 x_a0] from rfl)
    otherwise ⟨hl_0, hl_1, hl_2, hl_3⟩ using hn_a0
  body_group_step with cases_0_1_eo__24get_5fbv_5fpoly_5fnorm_5frec_spec n ih s1 a0 x_a0 hinv1 h64 (hG.rem hrem) h_a0 hn_a0
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0
    split (show [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0, EoCases.__get_bv_poly_norm_rec.case_4 x_a0] = [EoCases.__get_bv_poly_norm_rec.case_0 x_a0, EoCases.__get_bv_poly_norm_rec.case_1 x_a0, EoCases.__get_bv_poly_norm_rec.case_2 x_a0, EoCases.__get_bv_poly_norm_rec.case_3 x_a0] ++ [EoCases.__get_bv_poly_norm_rec.case_4 x_a0] ++ [] from rfl)
    otherwise ⟨hl_4⟩ using hn_a0 hl_0 hl_1 hl_2 hl_3
  body_stuck hinv2 hG using hn_a0 hl_0 hl_1 hl_2 hl_3 hl_4 in EoCases.__get_bv_poly_norm_rec.case_0 EoCases.__get_bv_poly_norm_rec.case_1 EoCases.__get_bv_poly_norm_rec.case_2 EoCases.__get_bv_poly_norm_rec.case_3 EoCases.__get_bv_poly_norm_rec.case_4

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
  case_step with case_0_eo__24get_5fbv_5fpoly_5fnorm_5fsummands_spec n ih s a0 x_a0 hinv h64 hrem h_a0 hn_a0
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

end pathos_compiled_checker
